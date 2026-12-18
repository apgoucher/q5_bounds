import Q5Bounds.Q5.Lower.Frontend.CodeTransposeTable
import Q5Bounds.Q5.Lower.Frontend.CodeGroundReflection
import Q5Bounds.Q5.Lower.Frontend.CodeEquationUnion
import Q5Bounds.Q5.Lower.Frontend.CodePreparedBlock

/-! # Reading the selected table at an actual oriented triple -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K N get ap pad carry comp)
open SetArithmetic (rename two three)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit iffF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide.Graph (casesOr)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Atoms.Equation (comparePairs openTriple)
namespace Table
variable {M b c q t z u v τ' i' j' : Fin n}

private def args (b c q t τ i j : Fin n) : Fin 7 → Fin n :=
  Fin.cases b (Fin.cases c (Fin.cases q (Fin.cases t (three τ i j))))

private theorem move (E : Order.EqEnv Γ)
    (e : Pf Γ (.eq τ' τ) 4096) (l : Pf Γ (.eq i' i) 4096) (r : Pf Γ (.eq j' j) 4096)
    (a : Pf Γ (arrow b c q t τ' i' j') 48) : Pf Γ (arrow b c q t τ i j) 8192 := by
  let x := args b c q t τ' i' j'
  let y := args b c q t τ i j
  let P := arrow (0 : Fin 7) 1 2 3 4 5 6
  have h : ∀ k, Pf Γ (.eq (x k) (y k)) 4096 :=
    Fin.cases (pad (E.refl b) (by decide)) (Fin.cases (pad (E.refl c) (by decide))
      (Fin.cases (pad (E.refl q) (by decide)) (Fin.cases (pad (E.refl t) (by decide))
        (Fin.cases e (Fin.cases l (Fin.cases r fun a => a.elim0))))))
  have s : depth P ≤ 210 := depArrow ..
  have u := E.substitute P (s.trans (by decide)) x y h
  unfold P at u s
  rw [renArrow,renArrow] at u
  exact pad (ap u a) (by omega)

private theorem recover (E : Order.EqEnv Γ)
    (h : Pf Γ (row z b c q t τ' i' j' v) 0)
    (inner : Pf Γ (VonNeumannArithmetic.ordered i j u) 48)
    (outer : Pf Γ (VonNeumannArithmetic.ordered τ u z) 48) :
    Pf Γ (arrow b c q t τ i j) 8192 := by
  have w := Hit.mk h ((depRow ..).trans (by decide))
  obtain ⟨a,b'⟩ := comparePairs E w.right.left.pf outer (E.refl z)
  obtain ⟨x,y⟩ := comparePairs E (pad w.left.pf (by decide)) inner (E.symm b')
  exact move E (pad a (by decide)) (pad x (by decide)) (pad y (by decide)) w.right.right.pf

private theorem found (h : Pf Γ (defines S M b c q t) 0)
    (m : Pf Γ (.mem z S) 48) : Pf Γ (test z b c q t) 73 := by
  have p := Hit.mk (atCode h z) (by
    have s := depTest z b c q t
    simp only [iffF,depth,depth_and]
    omega)
  exact (p.left.ap m).right.pf

theorem read (E : Order.EqEnv Γ) (h : Pf Γ (defines S M b c q t) 0)
    (r : Pf Γ (tripleF S τ i j) 0) : Pf Γ (arrow b c q t τ i j) 9000 := by
  refine pad (openTriple (a:=arrow b c q t τ i j) (d:=8387)
    (pad r (by decide)) ((depArrow ..).trans (by decide)) ?_) (by decide)
  intro m Δ f x u z inner outer mem
  have h' := carry x h
  rw [renDefines] at h'
  have w := found h' mem
  let P := row (up4 z) (up4 (f b)) (up4 (f c)) (up4 (f q)) (up4 (f t)) 3 2 1 0
  let Λ := P :: Δ.map (rename (Prepared.shiftSlots m 4))
  have y : Force.extend up4 Δ Λ := fun _ g => .tail _ (List.mem_map_of_mem g)
  have l : Pf Λ (VonNeumannArithmetic.ordered (up4 (f i)) (up4 (f j)) (up4 u)) 48 :=
    carry y inner
  have v : Pf Λ (VonNeumannArithmetic.ordered (up4 (f τ)) (up4 u) (up4 z)) 48 :=
    carry y outer
  have a : Pf Λ P 0 := get List.mem_cons_self
  have out := recover (E.map (comp x y)) a l v
  refine Prepared.openBlock (m:=4) (u:=P) (v:=rename f (arrow b c q t τ i j))
    (d:=73) (e:=8192) w ?_ ?_ ?_
  · rw [renArrow,renArrow]
    exact out
  · exact Order.room ((depTest z (f b) (f c) (f q) (f t)).trans (by decide))
  · rw [price,depth_rename]
    exact Order.room ((depArrow b c q t τ i j).trans (by decide))

/-! ## The two sides of an ordinal offset -/
variable {β G : Fin n}

def side (q t τ i : Fin n) := andF (.mem i τ) (under q t τ i)

def facts (q t τ i j : Fin n) :=
  andF (.mem i τ) (andF (.mem j τ)
    (andF (side q t τ i) ((side q t τ j).imp (.mem j j))))

def data (q t τ i j β G : Fin n) :=
  andF (segment q t τ β)
    (andF (.mem i β) (andF (admissible G τ β) (entry G i j)))

theorem depData (q t τ i j β G : Fin n) : depth (data q t τ i j β G) ≤ 100 := by
  simp only [data,depth_and,depSegment,depGraph,depth,depEntry]
  decide

theorem depSide (q t τ i : Fin n) : depth (side q t τ i) = 56 := by
  simp only [side,under,used,depth_ex,depth_and,Switch.orDepth,depHas,depth]
  rfl

theorem depFacts (q t τ i j : Fin n) : depth (facts q t τ i j) ≤ 100 := by
  simp only [facts,depth,depth_and,depSide]
  decide

private theorem openData (h : Pf Γ (data q t τ i j β G) 0) :
    Pf Γ (facts q t τ i j) 256 := by
  have a := Hit.mk h ((depData q t τ i j β G).trans (by decide))
  have seg := a.left
  have p := a.right
  have m := p.left
  have v := p.right
  have g := v.left
  have x := v.right
  have act := ((g.atSlot i).atSlot j).ap x.pf
  have w := act.right.right.right
  have atI : Hit Γ (iffF (.mem i β) (side q t τ i)) 26 := seg.atSlot i
  have atJ : Hit Γ (iffF (.mem j β) (side q t τ j)) 26 := seg.atSlot j
  have covered := atI.left.ap m.pf
  have atEnd : Hit Γ (iffF (.mem j j) (orF (.mem j β) (earlier G i j))) 151 :=
    w.atSlot j
  let A := side q t τ j
  have t₁ := ap (extra A atJ.right.pf) (get (d:=0) List.mem_cons_self)
  have t₂ := Switch.left (B:=earlier G i j) t₁ atEnd.right.assume.size
  have imp := (ap (extra A atEnd.right.pf) t₂).impI
  have final : Pf Γ (.imp A (.mem j j)) 180 := by
    apply imp.enlarge _ (by decide)
    have z := depSide q t τ j
    simp only [A,price,depth,K]
    omega
  have step := Order.Compose.done act.left.pf
  have stem := Order.Compose.done act.right.left.pf
  have hh := step.leftRight (stem.leftRight ((Order.Compose.done covered.pf).leftRight
    (Order.Compose.done final)))
  exact pad (hh ((depFacts ..).trans (by decide))) (by decide)

theorem sides (h : Pf Γ (offset q t τ i j) d) :
    Pf Γ (facts q t τ i j) (max d 352+3) := by
  let P := data q.succ.succ t.succ.succ τ.succ.succ i.succ.succ j.succ.succ 1 0
  refine Prepared.openBlock (m:=2) (u:=P) (v:=facts q t τ i j) (d:=d) (e:=256)
    h ?_ ?_ (Order.room ((depFacts q t τ i j).trans (by decide)))
  · have a : Pf (P :: Γ.map (rename (Prepared.shiftSlots n 2))) P 0 := get List.mem_cons_self
    exact openData a
  · exact Order.room ((depOffset q t τ i j).trans (by decide))

abbrev noSelf := GroundMatrix.Reflection.noSelf

theorem noSelfInput {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (closedAtInput noSelf :: Ω) :=
  h.consClosed GroundMatrix.Reflection.irreflexive (by decide) (by decide)

theorem noChain (irr : Order.closed n noSelf ∈ Γ)
    (a : Pf Γ (facts q t τ j i) 9500) (b : Pf Γ (facts q t τ i k) 9500) :
    Pf Γ .bot 9600 := by
  have l := (Hit.mk a ((depFacts q t τ j i).trans (by decide))).right.right.right
  have r := (Hit.mk b ((depFacts q t τ i k).trans (by decide))).right.right.left
  have h : Hit Γ (.all (N (.mem 0 0))) 0 := ⟨get irr,of_decide_eq_true rfl⟩
  exact pad (ap (h.atSlot i).pf (ap l.pf r.pf)) (by decide)

end Table

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
