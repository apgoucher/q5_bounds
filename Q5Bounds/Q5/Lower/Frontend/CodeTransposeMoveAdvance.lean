import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveAdded
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveAdmits
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveValue
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveTotal

/-! # A missing value would give a larger admissible graph

After constructing the next ordinal by Separation, adjoin that pair.
The new graph is admissible, so its new pair was already in the union.
The contradiction establishes progress in membership induction.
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

variable {E D a x u y : Fin n}
open Table (admissible value renAdm equalAx noSelf depGraph depEntry)
open Order.Compose (up)
open SetArithmetic (two)

open Order.Compose.Joint.Ordinals (Inputs)
open Atoms.Equation (Unions)

private theorem forcedEntry (e : EqEnv Γ) (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ)
    (irr : Order.closed n noSelf ∈ Γ) (c : Candidate Γ G τ β)
    (g : Pf Γ (admissible G τ β) 0) (absent : Pf Γ (N (ex (entry G.succ i.succ 0))) 0)
    (q : Pf Γ (piece G τ β i j) (2^140)) : Pf Γ (entry G i j) (2^204) := by
  refine pad (insert (P:=entry G i j) (d:=2^203) e pair un G i j
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f u D z
  have h := carry u g
  have v := carry u q
  rw [renAdm] at h
  rw [renPiece] at v
  have a := adjoin (i:=f i) (e.map u) (u _ irr) h (carry u absent) v z
  let P := admissible D (f τ) (f β)
  let R := entry D (f i) (f j)
  let l := comp (plusHyp Δ P) (plusHyp _ R)
  have ret := ((c.map u).map l).fromEntry (G:=D) (u:=f i) (v:=f j)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((ret.inlineProof (extra P z.fresh)).inlineProof a) (by decide)

private theorem fill (e : EqEnv Γ) (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ)
    (irr : Order.closed n noSelf ∈ Γ) (c : Candidate Γ G τ β)
    (g : Pf Γ (admissible G τ β) 0)
    (q : Pf Γ (piece G τ β i j) (2^140)) :
    Pf Γ (ex (entry G.succ i.succ 0)) (2^205) := by
  let P := N (ex (entry G.succ i.succ 0))
  let u := plusHyp Γ P
  have absent : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have t := forcedEntry (i:=i) (j:=j) (e.push P) (.tail _ pair) (un.map u)
    (.tail _ irr) (c.map u) (extra _ g) absent (extra _ q)
  have v : Pf (P :: Γ) (ex (entry G.succ i.succ 0)) (2^204+12) :=
    (Goal.witness j (done t)) (of_decide_eq_true rfl)
  exact (ap absent v).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

theorem Candidate.advance (c : Candidate Γ G τ β) (k : Inputs Γ) (pair : Order.pairLaw n ∈ Γ)
    (un : Unions Γ) (irr : Order.closed n noSelf ∈ Γ) (ext : Ext Γ)
    (agree : Order.closed n equalAx ∈ Γ) (law : Order.closed n nextLaw ∈ Γ)
    (co : Pf Γ (coordinateF τ) 0) (bt : Pf Γ (.mem β τ) 24)
    (g : Pf Γ (admissible G τ β) 0) : Advance Γ G τ := by
  intro m Δ f u i lt ih
  have h := carry u g
  have t := carry u co
  rw [renAdm] at h
  rw [renCoord] at t
  have v := nextValue (k.map u) (u _ irr) (ext.map u) (u _ agree) (u _ law) t
    (carry u bt) (pad lt (by decide)) h
  have hit := Hit.mk v (Value.size ..)
  let P := andF (.mem 0 (f τ).succ) (value (f G).succ (f β).succ i.succ 0)
  let l := Order.added P Δ
  let w := comp u l
  have q : Goal (P :: Δ.map (rename Fin.succ))
      (piece (f G).succ (f τ).succ (f β).succ i.succ 0) (2^140) :=
    ((done (carry l lt)).leftRight ((done hit.opened.left.pf).leftRight
      ((done (carry l ih)).leftRight (done hit.opened.right.pf)))).raise (by decide)
  have a := carry w g
  rw [renAdm] at a
  have r := fill (i:=i.succ) (j:=0) (k.ground.equality.map w) (Graph.carryPair w pair)
    (un.map w) (w _ irr) (c.map w) a (q ((sizePiece ..).trans (by decide)))
  exact pad (hit.elim (p:=ex (entry (f G).succ i.succ 0)) (e:=2^205)
    (done r) (of_decide_eq_true rfl)) (by decide)

/-- These are the only additional registrations for the offset recursion. -/
def offsetRules : List GroundRules.Rule := [candidateRule,nextRule,inductionRule]

theorem allOffsets (high : CheckRank.Frame Γ b M)
    (k : Inputs Γ) (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ)
    (irr : Order.closed n noSelf ∈ Γ) (ext : Ext Γ) (eq : Order.closed n equalAx ∈ Γ)
    (paid : GroundRules.Ready Γ offsetRules) : Totals Γ b := by
  have law := paid nextRule (.tail _ (.head _))
  intro m₀ Δ₀ f₀ u
  refine totals high (paid candidateRule (.head _))
    (paid inductionRule (.tail _ (.tail _ (.head _)))) ?_ ?_ u
  · intro m Δ f i τ β E _ _ _ c
    exact c.admits (k.ground.equality.map i) (ext.map i) (i _ eq)
  · intro m Δ f i τ β E _ co bt c g
    exact c.advance (k.map i) (Graph.carryPair i pair) (un.map i)
      (i _ irr) (ext.map i) (i _ eq) (i _ law) co bt g

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
