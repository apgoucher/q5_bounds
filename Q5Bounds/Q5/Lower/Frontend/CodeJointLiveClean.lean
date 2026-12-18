import Q5Bounds.Q5.Lower.Frontend.CodeJointLiveRows

/-! # Extending the whole name domain to certify a new name

For a set A satisfying Rows take S = N ∪ {A}. Entries of old members
of S already satisfy the two clauses by oldRow. For A use Rows. The
family S itself does not require a rank bound, only the set A does.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (carrierF inLevelF)
open Force (Pf K Site named pad get ap carry comp)
open Order.Compose (Hit Goal done)
open Decide
variable {n m d l : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w : Site n} {W κ L b M g p c t A S C y z u v x r : Fin n}

open private NameChild.clean NameChild.family NameChild.carrier NameChild.certified
    NameChild.renFamily NameChild.renCarrier NameChild.atName
  from Q5Bounds.Q5.Lower.Frontend.CodeNameChild
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem Rows.map (a : Rows Γ w A) (i : Force.extend f Γ Δ) :
    Rows Δ (w.map f) (f A) := fun j => a (comp i j)

private theorem changeParent (E : Order.EqEnv Γ) (j : Pf Γ (entry z y c) 0)
    (m : Pf Γ (.eq z A) 0) : Pf Γ (entry A y c) 400 := by
  have k : ∀ i, Pf Γ (.eq (three z y c i) (three A y c i)) 2 :=
    Fin.cases (pad m (by decide)) (Fin.cases (E.refl y)
      (Fin.cases (E.refl c) (fun i => i.elim0)))
  have q := E.substitute (entry (0 : Fin 3) 1 2) (of_decide_eq_true rfl)
    (three z y c) (three A y c) k
  rw [Graph.entryEq,Graph.entryEq,AddSeed.entryDepth] at q
  exact pad (ap q j) (by decide)

private theorem inFamily (a : FamilySite.Data Γ w W κ L b M) (rows : Rows Γ w A)
    (aj : Pf Γ (Graph.adjoin w.names A S) 0) (m : Pf Γ (.mem z S) 0)
    (j : Pf Γ (entry z y c) 0) : Pf Γ (Family.entryClauses w.carrier S y c) (2^140+495) := by
  let i := Force.addContext Γ (named w z)
  have l := oldRow (x:=z) (y:=y) (c:=c) (a.map i) (get List.mem_cons_self) (Order.extra _ j)
  let P := HF.Formula.eq z A
  let Q := entry A y c
  have b₀ := changeParent (A:=A) (a.high.ground.equality.push P)
    (Order.extra P j) (get List.mem_cons_self)
  let k : Force.extend id Γ (Q :: P :: Γ) :=
    Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
  have r := (rows k y c (get List.mem_cons_self)).inlineProof b₀
  have q : Pf Γ (Family.entryClauses w.carrier w.names y c) (2^140+420) :=
    Graph.casesOr ((Graph.atAdjoin aj z).left.ap m) (of_decide_eq_true rfl) l r
  have v := Graph.oldMember aj (q.left (of_decide_eq_true rfl))
  exact v.andI (q.right (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

theorem clean (a : FamilySite.Data Γ w W κ L b M) (rows : Rows Γ w A)
    (aj : Pf Γ (Graph.adjoin w.names A S) 0) :
    Pf Γ (NameChild.clean w.carrier S) (2^140+511) := by
  let P := HF.Formula.mem 0 S.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  let Θ := Δ.map (rename Fin.succ)
  let Ξ := entry (2 : Fin (n+3)) 1 0 :: Θ.map (rename Fin.succ)
  have i := Order.added P Γ
  have j : Force.extend Fin.succ Δ Θ := fun _ w => List.mem_map_of_mem w
  have k : Force.extend Fin.succ Θ Ξ := fun _ w => .tail _ (List.mem_map_of_mem w)
  have f := comp i (comp j k)
  have m : Pf Ξ (.mem 2 S.succ.succ.succ) 0 :=
    carry (comp j k) (get (u:=P) List.mem_cons_self)
  have p := inFamily (a.map f) (rows.map f) (Graph.mapAdjoin f aj)
    m (y:=1) (c:=0) (get List.mem_cons_self)
  have goal : Goal Γ (NameChild.clean w.carrier S) (2^140+511) :=
    (done p).imp.all.all.imp.all
  exact goal (of_decide_eq_true rfl)

theorem certified (a : FamilySite.Data Γ w W κ L b M) (rows : Rows Γ w A)
    (aj : Pf Γ (Graph.adjoin w.names A S) 0) (rank : Pf Γ (.mem A M) (2^140)) :
    Pf Γ (named w A) (2^140+608) := by
  have l := Order.Compose.inOfMem a.high.lev rank
  have h := (NameChild.atName a.names A).right
  have mem := Graph.newMember a.high.ground.equality aj
  have cl := clean a rows aj
  have fam : Goal Γ (NameChild.family A w.carrier) (2^140+547) := by
    refine Goal.witness (P:=andF (.mem A.succ 0) (NameChild.clean w.carrier.succ 0)) S ?_
    rw [Line.rename_and]
    exact (done mem).leftRight (done cl)
  have witness : Goal Γ (NameChild.certified A b) (2^140+583) := by
    refine Goal.witness (P:=andF (NameChild.carrier 0 b.succ) (NameChild.family A.succ 0))
      w.carrier ?_
    rw [Line.rename_and,NameChild.renCarrier,NameChild.renFamily]
    exact (done a.carrier).leftRight fam
  have ok := ((done l).leftRight witness) h.assume.size
  exact ap h.pf ok

theorem ofRows (a : FamilySite.Data Γ w W κ L b M) (pair : Order.pairLaw n ∈ Γ)
    (unions : Atoms.Equation.Unions Γ) (rows : Rows Γ w A) (rank : Pf Γ (.mem A M) (2^140)) :
    Pf Γ (named w A) (2^142) := by
  let P := Graph.adjoin w.names.succ A.succ 0
  let i := Order.added P Γ
  have adj : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have l := certified (a.map i) (rows.map i) adj (carry i rank)
  have e := Graph.adjoinExists a.high.ground.equality pair unions w.names A
  exact pad (e.exE (q:=named w A) l (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
end
