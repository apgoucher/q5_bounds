import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveBase
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeStrict

/-! # A common bound on the two endpoints of every incident arrow

Fix the value h at the segment bound β. Its equation contains β and
the successors of outputs at earlier keys. Agreement of admissible
graphs allows an arbitrary arrow to use this equation, even when
the two chosen segments or graphs differ as variables.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K N get ap pad carry comp)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF dep_coord)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (extra EqEnv)
open Order.Compose (Hit Goal done iffF renCoord)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {M S b c p t τ β G i j : Fin n}

open private Table.earlierIntro from Q5Bounds.Q5.Lower.Frontend.CodeTransposeStrict
variable {h γ H : Fin n}

structure Ceiling (Γ : List (HF.Formula n)) (p t τ β G h : Fin n) : Prop where
  eq : EqEnv Γ
  ext : Ext Γ
  law : Order.closed n Table.equalAx ∈ Γ
  witness : Hit Γ (copy p t τ β G) 0
  entryAt : Pf Γ (entry G β h) 0

theorem Ceiling.map (a : Ceiling Γ p t τ β G h) (u : Force.extend f Γ Δ) :
    Ceiling Δ (f p) (f t) (f τ) (f β) (f G) (f h) := by
  have q := a.witness.map u
  rw [renCopy] at q
  exact ⟨a.eq.map u,a.ext.map u,u _ a.law,q,carry u a.entryAt⟩

theorem Ceiling.row (a : Ceiling Γ p t τ β G h) :
    Hit Γ (andF (.mem β τ) (andF (.mem h τ)
      (andF (Table.initial G β) (Table.value G β β h)))) 77 :=
  ((a.witness.right.right.left.atSlot β).atSlot h).ap a.entryAt

private theorem Ceiling.valueAt (a : Ceiling Γ p t τ β G h) (x : Fin n) :
    Hit Γ (iffF (.mem x h) (orF (.mem x β) (Table.earlier G β x))) 151 :=
  a.row.right.right.right.atSlot x

private theorem Ceiling.earlier (a : Ceiling Γ p t τ β G h)
    (z : Hit Γ (Table.data p t τ i j γ H) 0) (l : Pf Γ (.mem i β) 112) :
    Pf Γ (.mem j h) 14000 := by
  have k : Hit Γ (ex (entry G.succ i.succ 0)) 152 :=
    (a.row.right.right.left.atSlot i).ap l
  refine pad (openAt (Q:=.mem j h) k.pf (e:=13700)
    ((Table.depEntry ..).le.trans (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ f r
  have v := a.map f
  have u := z.map f
  rw [Table.renData] at u
  have agree := Table.compareEntries v.eq v.ext v.law
    u.left v.witness.left u.right.right.left.pf v.witness.right.right.left.pf
    u.right.right.right.pf (k:=0) (pad r (by decide))
  let P := HF.Formula.mem i.succ β.succ
  have e := Table.earlierIntro (k:=β.succ) (get (u:=P) List.mem_cons_self)
    (extra P r) (extra P agree)
  have w := (v.valueAt j.succ).right
  have q := Switch.right (A:=.mem j.succ β.succ) e w.assume.size
  exact pad (cite (carry f l) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    ((w.under P).ap q).pf) (by decide)

theorem Ceiling.endpoints (a : Ceiling Γ p t τ β G h)
    (z : Hit Γ (Table.data p t τ i j γ H) 0) :
    Pf Γ (andF (.mem i h) (.mem j h)) 14024 := by
  have e := Table.segmentEq a.ext z.left a.witness.left
  have l := ap (a.eq.mem (a.eq.refl i) e) z.right.left.pf
  have q := (a.valueAt i).right
  have left := q.ap (Switch.left (B:=Table.earlier G β i) l q.assume.size)
  exact left.pf.andI (a.earlier z (pad l (by decide))) (of_decide_eq_true rfl)

theorem Ceiling.arrow (a : Ceiling Γ p t τ β G h)
    (d : Pf Γ (Table.defines S M b c p t) 0) (tij : Pf Γ (tripleF S τ i j) 0) :
    Pf Γ (andF (.mem i h) (.mem j h)) 14120 := by
  let A := Table.data p.succ.succ t.succ.succ τ.succ.succ i.succ.succ j.succ.succ 1 0
  have z := (Table.projections a.eq d tij).2.2.2
  refine openPair (A:=A) (e:=14024) (Q:=andF (.mem i h) (.mem j h)) z
    ((Table.depData ..).trans (by decide)) (of_decide_eq_true rfl) ?_
  intro Δ f u
  exact (a.map f).endpoints (i:=i.succ.succ) (j:=j.succ.succ) (γ:=1) (H:=0)
    ⟨u,(Table.depData ..).trans (by decide)⟩

theorem Ceiling.incidentBound (a : Ceiling Γ p t τ β G h)
    (d : Pf Γ (Table.defines S M b c p t) 0) (ij : Pf Γ (incident S τ i j) 0) :
    Pf Γ (.mem i h) 14164 := by
  let X := tripleF S τ i j
  let Y := tripleF S τ j i
  have l := (a.map (plusHyp Γ X)).arrow (i:=i) (j:=j) (extra X d) (get List.mem_cons_self)
  have r := (a.map (plusHyp Γ Y)).arrow (i:=j) (j:=i) (extra Y d) (get List.mem_cons_self)
  exact Switch.casesIncident ij (of_decide_eq_true rfl)
    (l.left (of_decide_eq_true rfl)) (r.right (of_decide_eq_true rfl))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
