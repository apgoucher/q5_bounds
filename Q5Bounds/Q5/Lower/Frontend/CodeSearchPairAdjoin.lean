import Q5Bounds.Q5.Lower.Frontend.CodeAddSeedBase
import Q5Bounds.Q5.Lower.Frontend.CodeNumberSetup

/-! # Pairing from the empty member of an inductive set and two adjunctions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open AddSeed (Pf get extra ap)
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic

def insertAt {n : Nat} (g p A : Fin n) := HF.Formula.all
  (andF ((HF.Formula.mem 0 A.succ).imp (orF (.mem 0 g.succ) (.eq 0 p.succ)))
    ((orF (.mem 0 g.succ) (.eq 0 p.succ)).imp (.mem 0 A.succ)))

def adjoinF : HF.Formula 0 := .all (.all (ex (insertAt 2 1 0)))

variable {n : Nat} {Γ : List (HF.Formula n)} {x y e s z : Fin n}

private theorem zeroMember (k : Pf Γ (LaverWA0.VonNeumannArithmetic.inductiveSet x) 0) : Pf Γ (ex (empty 0)) 84 := by
  let P := andF (empty 0) (HF.Formula.mem 0 x.succ)
  have p : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have a := p.left (of_decide_eq_true rfl)
  exact (k.left (of_decide_eq_true rfl)).exE (a.exFresh (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem getEmpty (i : Order.closed n NumberSetup.seed ∈ Γ) :
    Pf Γ (ex (empty 0)) 132 := by
  have t : Pf Γ (ex (LaverWA0.VonNeumannArithmetic.inductiveSet 0)) 0 := get i
  have k : Pf (LaverWA0.VonNeumannArithmetic.inductiveSet 0 :: Γ.map (rename Fin.succ)) (LaverWA0.VonNeumannArithmetic.inductiveSet 0) 0 :=
    get List.mem_cons_self
  exact t.exE (q:=ex (empty 0)) (zeroMember k) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem insert (a : Order.closed n adjoinF ∈ Γ) (g p : Fin n) :
    Pf Γ (ex (insertAt g.succ p.succ 0)) 4 := by
  have t : Deriv Γ (.all (.all (ex (insertAt 2 1 0)))) 0 0 := .hyp a
  exact ((t.allE g).allE p).enlarge (of_decide_eq_true rfl) le_rfl

private theorem readPair (a : Pf Γ (empty e) 0) (b : Pf Γ (insertAt e x s) 0)
    (c : Pf Γ (insertAt s y z) 0) : Pf Γ (doubleton x y z) 128 := by
  let Δ := Γ.map (rename Fin.succ)
  let E := HF.Formula.mem 0 e.succ
  let S := HF.Formula.mem 0 s.succ
  let Z := HF.Formula.mem 0 z.succ
  let X := HF.Formula.eq 0 x.succ
  let Y := HF.Formula.eq 0 y.succ
  have ha : Pf Δ (E.imp .bot) 2 := a.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have hb : Pf Δ (andF (S.imp (orF E X)) ((orF E X).imp S)) 2 :=
    b.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have hc : Pf Δ (andF (Z.imp (orF S Y)) ((orF S Y).imp Z)) 2 :=
    c.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have sx : Pf Δ (S.imp X) 30 := by
    have k := ap (AddSeed.extra S (hb.left (of_decide_eq_true rfl))) (get (d:=0) List.mem_cons_self)
    exact (ap k (AddSeed.extra _ ha)).impI.enlarge (of_decide_eq_true rfl) le_rfl
  have xs : Pf Δ (X.imp S) 30 := by
    have k : Pf (X :: Δ) (orF E X) 2 :=
      (AddSeed.extra (E.imp .bot) (get (d:=0) List.mem_cons_self)).impI.enlarge (of_decide_eq_true rfl) le_rfl
    exact (ap (AddSeed.extra _ (hb.right (of_decide_eq_true rfl))) k).impI.enlarge
      (of_decide_eq_true rfl) (by decide)
  have f : Pf Δ (Z.imp (orF X Y)) 64 := by
    have k := ap (AddSeed.extra Z (hc.left (of_decide_eq_true rfl))) (get (d:=0) List.mem_cons_self)
    have j : Pf (S :: X.imp .bot :: Z :: Δ) X 31 :=
      ap (AddSeed.extra _ (AddSeed.extra _ (AddSeed.extra _ sx))) (get (d:=0) List.mem_cons_self)
    have no := ap (get (d:=0) (.tail _ List.mem_cons_self)) j
    exact ((AddSeed.extra (X.imp .bot) k).mp no.impI).impI.impI.enlarge (of_decide_eq_true rfl) (by decide)
  have g : Pf Δ ((orF X Y).imp Z) 64 := by
    have k : Pf (orF X Y :: Δ) (orF X Y) 0 := get List.mem_cons_self
    have j : Pf (X :: S.imp .bot :: orF X Y :: Δ) S 31 :=
      ap (AddSeed.extra _ (AddSeed.extra _ (AddSeed.extra _ xs))) (get (d:=0) List.mem_cons_self)
    have no := ap (get (d:=0) (.tail _ List.mem_cons_self)) j
    have l := ((AddSeed.extra (S.imp .bot) k).mp no.impI).impI
    exact ((AddSeed.extra _ (hc.right (of_decide_eq_true rfl))).mp l).impI.enlarge
      (of_decide_eq_true rfl) (by decide)
  exact (f.andI g (of_decide_eq_true rfl)).allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem make (i : Order.closed n NumberSetup.seed ∈ Γ)
    (a : Order.closed n adjoinF ∈ Γ) (x y : Fin n) :
    Pf Γ (ex (doubleton x.succ y.succ 0)) 284 := by
  let Δ := empty 0 :: Γ.map (rename Fin.succ)
  let Ξ := insertAt 1 x.succ.succ 0 :: Δ.map (rename Fin.succ)
  let Θ := insertAt 1 y.succ.succ.succ 0 :: Ξ.map (rename Fin.succ)
  have a' : Order.closed (n+1) adjoinF ∈ Δ :=
    .tail _ (List.mem_map_of_mem (f:=rename Fin.succ) a)
  have a'' : Order.closed (n+2) adjoinF ∈ Ξ :=
    .tail _ (List.mem_map_of_mem (f:=rename Fin.succ) a')
  have t : Pf Θ (doubleton x.succ.succ.succ y.succ.succ.succ 0) 128 :=
    readPair (e:=2) (s:=1) (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have h : Pf Ξ (ex (doubleton x.succ.succ.succ y.succ.succ.succ 0)) 188 :=
    (insert a'' 0 y.succ.succ).exE (q:=ex (doubleton x.succ.succ.succ y.succ.succ.succ 0))
      (t.exFresh (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have j : Pf Δ (ex (doubleton x.succ.succ y.succ.succ 0)) 236 :=
    (insert a' 0 x.succ).exE (q:=ex (doubleton x.succ.succ y.succ.succ 0))
      h (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact (getEmpty i).exE (q:=ex (doubleton x.succ y.succ 0)) j
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem pair : AddSeed.Pf (NumberSetup.seed :: adjoinF :: [Order.eqRefl, Order.eqSymm,
    Order.eqTrans, Order.eqMem, GroundMatrix.Equality.extF])
    (PureZFCore.sentence .pairing) 3000 := by
  let Δ := NumberSetup.seed :: adjoinF :: [Order.eqRefl, Order.eqSymm,
    Order.eqTrans, Order.eqMem, GroundMatrix.Equality.extF]
  have t : Pf ((Δ.map (rename Fin.succ)).map (rename Fin.succ)) (ex (doubleton 2 1 0)) 284 :=
    make List.mem_cons_self (.tail _ List.mem_cons_self) 1 0
  exact t.allI.allI.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
