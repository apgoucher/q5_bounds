import Q5Bounds.Q5.Lower.Frontend.CodeJointProjectedRank

/-! # Triple codes belong to the regular level containing their three entries. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open GraphKit.Orders (inLevelF dep_in)
open Force (Pf Site K get pad ap carry comp carryValid)
open Order.Compose
open Decide
open Q5Bounds.Choice.SetForcing

open Atoms.Equation (openOne makeSet)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)}
    {x y z t r j h c L b M α β : Fin n}
local notation "opair" => VonNeumannArithmetic.ordered

private theorem atBound (a : CheckRank.Frame Γ c L) (i : Pf Γ (.mem h c) 24)
    (l : Pf Γ (.mem α h) 48) (k : Pf Γ (.mem β h) 48)
    (st : Pf Γ (bounded t α) 24) (sr : Pf Γ (bounded r β) 24)
    (o : Pf Γ (opair t r j) 48) :
    Pf Γ (.mem j L) (2^110+96) := by
  have low := a.below i
  have x := fromLower low.ground low.ordinal low.existsLevel (lowerOfBound l st)
  have y := fromLower low.ground low.ordinal low.existsLevel (lowerOfBound k sr)
  apply pad (d:=max 99 (2^110)+48) _ (by decide)
  refine openOne (q:=.mem j L) (e:=2^110)
    (a.limit i).pf (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ f U
  have p := Hit.mk U (of_decide_eq_true rfl)
  have F := a.map f
  have m := F.below p.right.pf
  have q := Rank.pairRank (low.map f) m F.layer p.left.pf p.right.pf
    (x:=t.succ) (y:=r.succ) (z:=j.succ) ⟨carry f o,of_decide_eq_true rfl⟩
    (Rank.carryIn f x) (Rank.carryIn f y)
  exact pad (memOfIn F.layer.unif F.lev q) (by decide)

private theorem atIndices (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (l : Pf Γ (.mem α c) 24) (k : Pf Γ (.mem β c) 24)
    (st : Pf Γ (bounded t α) 24) (sr : Pf Γ (bounded r β) 24)
    (o : Pf Γ (opair t r j) 48) :
    Pf Γ (.mem j L) (2^123+495) := by
  let P := andF (.mem 0 c.succ) (andF (.mem α.succ 0) (.mem β.succ 0))
  have p := Hit.mk (Filter.commonBelow a pair e l k) (of_decide_eq_true rfl)
  have i := Order.added P Γ
  have t' := carry i st
  have r' := carry i sr
  rw [renBounded] at t' r'
  have q := atBound (j:=j.succ) (a.map i) p.opened.left.pf
    p.opened.right.left.pf p.opened.right.right.pf t' r' (carry i o)
  exact p.elim (p:=.mem j L) (done q) (of_decide_eq_true rfl)

private theorem atLevel (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (l : Pf Γ (.mem t L) (2^120)) (k : Pf Γ (.mem r L) (2^120))
    (o : Pf Γ (opair t r j) 48) :
    Pf Γ (.mem j L) (2^220) := by
  let P := andF (.mem 0 c.succ) (bounded t.succ 0)
  let Q := andF (.mem 0 c.succ.succ) (bounded r.succ.succ 0)
  have i := Order.added P Γ
  have f := Order.added Q (P :: Γ.map (rename Fin.succ))
  have g := comp i f
  have left := (a.values.character t).left.ap l
  have right := ((a.map i).values.character r.succ).left.ap (carry i k)
  have p := carry f left.opened.right.pf
  rw [renBounded] at p
  have h := atIndices (x:=x.succ.succ) (j:=j.succ.succ) 
    (a.map g) (Graph.carryPair g pair) (carry g e)
    (carry f left.opened.left.pf) right.opened.left.pf p right.opened.right.pf
    (carry g o)
  have y := right.elim (p:=.mem j.succ L.succ) (done h) (of_decide_eq_true rfl)
  exact pad (left.elim (p:=.mem j L) (done y) (of_decide_eq_true rfl)) (by decide)

private theorem pairIn (a : CheckRank.Frame Γ b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (empty z) 0) (l : Pf Γ (.mem x M) (2^221)) (u : Pf Γ (.mem y M) (2^221))
    (o : Pf Γ (opair x y j) 48) : Pf Γ (.mem j M) (2^223) := by
  let P := HF.Formula.mem x M
  let Q := HF.Formula.mem y M
  have i := Force.addContext Γ P
  have k := Force.addContext (P :: Γ) Q
  have t := atLevel (x:=z) (t:=x) (r:=y) (j:=j) (a.map (comp i k))
    (.tail _ (.tail _ pair)) (Order.extra Q (Order.extra P e))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (Order.extra Q (Order.extra P o))
  exact pad ((t.inlineProof (Order.extra P u)).inlineProof l) (by decide)

theorem codes (a : CheckRank.Frame Γ b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (ex (empty 0)) 512)
    {p x y : Fin n} (l : Pf Γ (.mem p M) (2^120))
    (u : Pf Γ (.mem x M) (2^120)) (v : Pf Γ (.mem y M) (2^120))
    {X : HF.Formula n} (sm : depth X ≤ 100)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ k z, Pf Δ (opair (f x) (f y) k) 48 → Pf Δ (opair (f p) k z) 48 →
      Pf Δ (.mem z (f M)) (2^225) → Pf Δ (rename f X) (2^226)) : Pf Γ X (2^227) := by
  have t := sm.trans (by decide : 100 ≤ 256)
  apply pad (d:=max 512 (2^226+96)+48) _ (by decide)
  refine openOne (e:=2^226+96) e (of_decide_eq_true rfl) t ?_
  intro Δ i E
  refine openOne (q:=rename Fin.succ X) (e:=2^226+48)
    (Order.makePairs (Graph.carryPair i pair) x.succ y.succ)
    (of_decide_eq_true rfl) (by rw [depth_rename]; exact t) ?_
  intro Θ j K
  have ij := comp i j
  have P := Graph.carryPair ij pair
  have k := atLevel (x:=1) (t:=x.succ.succ) (r:=y.succ.succ) (j:=0) (a.map ij) P
    (carry j E) (carry ij u) (carry ij v) (pad K (by decide))
  refine openOne (q:=rename Fin.succ (rename Fin.succ X)) (e:=2^226)
    (Order.makePairs P p.succ.succ 0)
    (of_decide_eq_true rfl) (by rw [depth_rename,depth_rename]; exact t) ?_
  intro Λ k' Z
  have g := comp ij k'
  have z := pairIn (z:=2) (x:=p.succ.succ.succ) (y:=1) (j:=0) (a.map g)
    (Graph.carryPair g pair) (carry (comp j k') E)
    (pad (carry g l) (by decide)) (pad (carry k' k) (by decide)) (pad Z (by decide))
  rw [Line.rename_comp,Line.rename_comp]
  exact go g 1 0 (pad (carry k' K) (by decide)) (pad Z (by decide)) (pad z (by decide))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
