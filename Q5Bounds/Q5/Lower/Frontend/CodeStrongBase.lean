import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticAgreement
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderLookupTests
import Q5Bounds.Q5.Lower.Frontend.CodeMulAdvance

/-! # Numerical induction for the decoder

Specialise a single five-slot Separation law to the numerical part of
a region. Unlike induction from an arbitrary inductive seed, every
witness encountered in both premises carries its number guard.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Strong
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddAdvance (induct)
open Iteration (starts closed existsNext zeroMem stepMem)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {y i j X B : Fin n} {P : HF.Formula 5} {σ : Fin 4 → Fin n}

abbrev K := 4 * 2^246
abbrev Pf (Γ : List (HF.Formula n)) (a : HF.Formula n) (d : Nat) := Deriv Γ a K d

theorem get (h : p ∈ Γ) : Pf Γ p d :=
  (Deriv.hyp h).enlarge (Nat.zero_le _) (Nat.zero_le _)

theorem pad (a : Pf Γ p d) (h : d ≤ e) : Pf Γ p e := a.enlarge le_rfl h

theorem ap (f : Pf Γ (.imp p q) d) (a : Pf Γ p e) : Pf Γ q (max d e + 1) :=
  (f.mp a).enlarge (max_le le_rfl le_rfl) le_rfl

theorem extra (a : HF.Formula n) (b : Pf Γ p d) : Pf (a :: Γ) p d :=
  b.weaken fun _ h => .tail _ h

theorem raise (a : HF.Formula (n+1)) (b : Pf Γ p d) :
    Pf (a :: Γ.map (rename Fin.succ)) (rename Fin.succ p) d :=
  extra _ (b.subst Fin.succ)

def test (P : HF.Formula 5) (σ : Fin 4 → Fin n) (i : Fin n) :=
  rename (Fin.cases i σ) P

def part (P : HF.Formula 5) (X : Fin n) (σ : Fin 4 → Fin n) (i : Fin n) :=
  andF (.mem i X) (test P σ i)

def row (P : HF.Formula 5) (X B : Fin n) (σ : Fin 4 → Fin n) (i : Fin n) :=
  andF ((HF.Formula.mem i B).imp (part P X σ i)) ((part P X σ i).imp (.mem i B))

def law (P : HF.Formula 5) (X B : Fin n) (σ : Fin 4 → Fin n) : HF.Formula n :=
  .all (row P X.succ B.succ (Fin.succ ∘ σ) 0)

def subset (P : HF.Formula 5) (X : Fin n) (σ : Fin 4 → Fin n) :=
  ex (law P X.succ 0 (Fin.succ ∘ σ))

theorem renameTest (f : Fin n → Fin m) (P : HF.Formula 5) (σ : Fin 4 → Fin n) (i : Fin n) :
    rename f (test P σ i) = test P (f ∘ σ) (f i) := by
  rw [test,Line.rename_comp,test]
  exact congrArg (fun g => rename g P) (funext (Fin.cases rfl fun _ => rfl))

theorem renameRow (f : Fin n → Fin m) (P : HF.Formula 5) (X B : Fin n)
    (σ : Fin 4 → Fin n) (i : Fin n) :
    rename f (row P X B σ i) = row P (f X) (f B) (f ∘ σ) (f i) := by
  simp only [row,part,Line.rename_and,rename,renameTest]

theorem renameLaw (f : Fin n → Fin m) (P : HF.Formula 5) (X B : Fin n)
    (σ : Fin 4 → Fin n) :
    rename f (law P X B σ) = law P (f X) (f B) (f ∘ σ) := by
  rw [law,rename,renameRow]
  rfl

theorem carry (i : Force.extend f Γ Δ) (h : Pf Γ p d) : Pf Δ (rename f p) d := by
  apply (h.subst f).weaken
  intro u hu
  obtain ⟨v,a,rfl⟩ := List.mem_map.mp hu
  exact i v a

theorem bind (Γ : List (HF.Formula n)) (t : HF.Formula (n+1)) :
    Force.extend Fin.succ Γ (t :: Γ.map (rename Fin.succ)) :=
  fun _ h => .tail _ (List.mem_map_of_mem h)

theorem room (h : depth p ≤ 4000) : price p + 64 ≤ K := by
  unfold price K
  omega

theorem fit (h : depth p ≤ 4000) : price p ≤ K :=
  (Nat.le_add_right ..).trans (room h)

theorem partSize (h : depth P ≤ 1000) (X : Fin n) (σ : Fin 4 → Fin n) (i : Fin n) : depth (part P X σ i) ≤ 1010 := by
  rw [part,depth_and,depth,test,depth_rename]
  omega

theorem rowSize (h : depth P ≤ 1000) (X B : Fin n) (σ : Fin 4 → Fin n) (i : Fin n) : depth (row P X B σ i) ≤ 1020 := by
  have t := partSize h X σ i
  simp only [row,depth_and,depth]
  omega

theorem subsetSize (h : depth P ≤ 1000) (X : Fin n) (σ : Fin 4 → Fin n) : depth (subset P X σ) ≤ 1030 := by
  have t := rowSize h X.succ.succ (0 : Fin (n+1)).succ (Fin.succ ∘ Fin.succ ∘ σ) 0
  rw [subset,depth_ex,law,depth]
  omega

theorem sepShape (P : HF.Formula 5) :
    RawSeparate.sepF P = Atoms.Equation.closeFive (subset P 0 Fin.succ) := rfl

theorem separate (a : Order.closed n (RawSeparate.sepF P) ∈ Γ) (h : depth P ≤ 1000)
    (X : Fin n) (σ : Fin 4 → Fin n) : Pf Γ (subset P X σ) 10 := by
  rw [sepShape] at a
  have t := Iteration.applyFive (p:=subset P 0 Fin.succ) (k:=K) a
    ((Nat.add_le_add_left (by decide : 20 ≤ 64) _).trans
      (room ((subsetSize h _ _).trans (by decide)))) (Fin.cases X σ)
  rw [subset,Line.rename_ex,renameLaw] at t
  exact t

/-- The two conjuncts supplied by the omega witness of a region. -/
def numbers (X : Fin n) : HF.Formula n :=
  .all (Superhuge.both (.mem 0 X.succ) (number 0))

structure Domain (Γ : List (HF.Formula n)) (X : Fin n) : Prop where
  domain : Pf Γ (induct X) 0
  guards : Pf Γ (numbers X) 0

theorem Domain.next (a : Domain Γ X) (p : HF.Formula (n+1)) :
    Domain (p :: Γ.map (rename Fin.succ)) X.succ :=
  ⟨raise p a.domain,raise p a.guards⟩

theorem Domain.guard (a : Domain Γ X) (h : Pf Γ (.mem i X) d) (small : d ≤ 511) :
    Pf Γ (number i) 512 := by
  have w : Pf Γ (Superhuge.both (.mem i X) (number i)) 2 :=
    (a.guards.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (w.left (of_decide_eq_true rfl)) h) (by omega)

structure Cases (Γ : List (HF.Formula n)) (P : HF.Formula 5) (σ : Fin 4 → Fin n) (d : Nat) : Prop where
  small : depth P ≤ 1000
  zero : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {i : Fin m}, Pf Δ (empty i) 24 → Pf Δ (number i) 512 → Pf Δ (test P (f ∘ σ) i) d
  step : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {i j : Fin m}, Pf Δ (successor i j) 24 → Pf Δ (number i) 512 → Pf Δ (number j) 512 →
      Pf Δ (test P (f ∘ σ) i) 51 → Pf Δ (test P (f ∘ σ) j) d

theorem Cases.map (a : Cases Γ P σ d) (u : Force.extend f Γ Δ) : Cases Δ P (f ∘ σ) d :=
  ⟨a.small,fun v => a.zero (Force.comp u v),fun v => a.step (Force.comp u v)⟩

private structure Cut (Γ : List (HF.Formula n)) (P : HF.Formula 5)
    (X B : Fin n) (σ : Fin 4 → Fin n) (d : Nat) : Prop where
  evidence : Pf Γ (law P X B σ) 0
  outer : Domain Γ X
  cases : Cases Γ P σ d

private theorem Cut.next (a : Cut Γ P X B σ d) (p : HF.Formula (n+1)) :
    Cut (p :: Γ.map (rename Fin.succ)) P X.succ B.succ (Fin.succ ∘ σ) d := by
  have t := raise p a.evidence
  rw [renameLaw] at t
  exact ⟨t,a.outer.next p,a.cases.map (bind _ _)⟩

private theorem Cut.split (a : Cut Γ P X B σ d) (i : Fin n) :
    Pf Γ ((HF.Formula.mem i B).imp (part P X σ i)) 26 ∧
    Pf Γ ((part P X σ i).imp (.mem i B)) 26 := by
  have b := rowSize a.cases.small X.succ B.succ (Fin.succ ∘ σ) 0
  have t := (a.evidence.allE i).enlarge
    (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  rw [renameRow] at t
  have r := fit ((rowSize a.cases.small X B σ i).trans (by decide))
  exact ⟨t.left r,t.right r⟩

private theorem Cut.read (a : Cut Γ P X B σ d) (m : Pf Γ (.mem i B) 0) :
    Pf Γ (test P σ i) 51 :=
  (ap (a.split i).1 m).right (fit ((partSize a.cases.small X σ i).trans (by decide)))

private theorem Cut.write (a : Cut Γ P X B σ d) (b : Pf Γ (.mem i X) 24)
    (t : Pf Γ (test P σ i) d) : Pf Γ (.mem i B) (d+51) :=
  pad (ap (a.split i).2 (b.andI t (fit ((partSize a.cases.small X σ i).trans (by decide))))) (by omega)

private theorem Cut.startsAt (a : Cut Γ P X B σ d) (t : Pf Γ (zeroMem X i) 0) :
    Pf Γ (starts B) (d+87) := by
  have e := t.left (of_decide_eq_true rfl)
  have s := a.cases.zero (Force.sameContext Γ) e
    (a.outer.guard (t.right (of_decide_eq_true rfl)) (by decide))
  have hit := a.write (t.right (of_decide_eq_true rfl)) s
  exact pad (Deriv.exI (p:=zeroMem B.succ 0) i
    (e.andI hit (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.movesAt (a : Cut Γ P X B σ d) (m : Pf Γ (.mem i B) 0)
    (t : Pf Γ (stepMem X i j) 0) : Pf Γ (existsNext B i) (d+87) := by
  have e := t.left (of_decide_eq_true rfl)
  have s := a.cases.step (Force.sameContext Γ) e
    (a.outer.guard ((ap (a.split i).1 m).left
      (fit ((partSize a.cases.small X σ i).trans (by decide)))) (by decide))
    (a.outer.guard (t.right (of_decide_eq_true rfl)) (by decide)) (a.read m)
  have hit := a.write (t.right (of_decide_eq_true rfl)) s
  exact pad (Deriv.exI (p:=stepMem B.succ i.succ 0) j
    (e.andI hit (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.start (a : Cut Γ P X B σ d) : Pf Γ (starts B) (d+135) := by
  let p := zeroMem X.succ 0
  have h := (a.next p).startsAt (i:=0) (get List.mem_cons_self)
  have t : Pf Γ (starts X) 24 := a.outer.domain.left (of_decide_eq_true rfl)
  exact pad (Deriv.exE (p:=p) (q:=starts B) t h
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.move (a : Cut Γ P X B σ d) (m : Pf Γ (.mem i B) 0) :
    Pf Γ (existsNext B i) (d+135) := by
  have f : Pf Γ (closed X) 24 := a.outer.domain.right (of_decide_eq_true rfl)
  have g : Pf Γ ((HF.Formula.mem i X).imp (existsNext X i)) 26 :=
    (f.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have u := ap g ((ap (a.split i).1 m).left (fit ((partSize a.cases.small X σ i).trans (by decide))))
  let p := stepMem X.succ i.succ 0
  have h := (a.next p).movesAt (i:=i.succ) (j:=0) (raise p m) (get List.mem_cons_self)
  exact pad (Deriv.exE (p:=p) (q:=existsNext B i) u h
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.finish (a : Cut Γ P X B σ d) (t : Pf Γ (number y) 512) :
    Pf Γ (test P σ y) (d+600) := by
  have b := (a.next (.mem 0 B.succ)).move (i:=0) (get List.mem_cons_self)
  have f : Pf Γ (closed B) (d+141) := b.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl
  have m : Pf Γ (induct B) (d+165) := pad (a.start.andI f (of_decide_eq_true rfl)) (by omega)
  have g : Pf Γ ((induct B).imp (.mem y B)) 514 :=
    (t.allE B).enlarge (of_decide_eq_true rfl) le_rfl
  have z := ap (a.split y).1 (ap g m)
  exact pad (z.right (fit ((partSize a.cases.small X σ y).trans (by decide)))) (by omega)

theorem Cases.induct (a : Cases Γ P σ d) (w : Domain Γ X)
    (s : Order.closed n (RawSeparate.sepF P) ∈ Γ) (t : Pf Γ (number y) 512) :
    Pf Γ (test P σ y) (d+648) := by
  let q := law P X.succ 0 (Fin.succ ∘ σ)
  let Ξ := q :: Γ.map (rename Fin.succ)
  have v := separate s a.small X σ
  have c : Cut Ξ P X.succ 0 (Fin.succ ∘ σ) d :=
    ⟨get List.mem_cons_self,w.next q,a.map (bind Γ q)⟩
  have g : Pf Ξ (rename Fin.succ (test P σ y)) (d+600) := by
    rw [renameTest]
    exact c.finish (y:=y.succ) (raise q t)
  have sm := a.small
  exact pad (Deriv.exE (p:=q) (q:=test P σ y) v g
    (room ((subsetSize sm X σ).trans (by decide)))
    (room (by rw [test,depth_rename]; omega))) (by omega)

end Q5Bounds.Frontend.SetProof.Strong
end
