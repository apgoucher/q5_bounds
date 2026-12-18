import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEntry

/-! # Opening actual representatives of the collected graph

Open both raw witnesses with all hypotheses in scope. Keep the
universal law for children of A available before the extra binders.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open RawCollect (guardRank)
open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

def children (a : Idx F) : Form F :=
  ((lit .here (up a)).imp (guard top)).forallFreeTop Kind.raw

theorem childrenOf (ga : Deduction Γ (guard (nm a)) 100 10)
    (small : F.length ≤ 20) (short : Γ.length ≤ 20) :
    Deduction Γ (children a) 100 100 := by
  have ind := Local.RankStep.hereditaryChildren (F:=F) (Γ:=Γ) small short
  unfold hereditary at ind
  apply ((ind.allE (nm a)).mp ga).enlarge (of_decide_eq_true rfl) (by decide)

theorem rChildren (ρ : VariableRenaming F G) (a : Idx F) :
    (children a).renameFree ρ = children (ρ a) := by
  rw [children,rename_forall]; rfl

structure Moves (Γ : Assumptions F) (g : C F) (a : Idx F) (d : Nat) : Prop where
  l : RawSeparate.Laws Γ (20000+d)
  s : Deduction Γ (Edge.scheme g) 5961 (112+d)
  c : Deduction Γ (children a) 100 (100+d)

theorem movesOpened : Moves opened (up classKey) (up .here) 0 :=
  ⟨available.l,edgeOpened,childrenOf available.ga (by decide +kernel) (by decide +kernel)⟩

theorem Moves.weaken (h : Moves Γ g a d) (q : Form F) : Moves (q :: Γ) g a (d+1) :=
  ⟨h.l.weaken q,h.s.weaken q,h.c.weaken q⟩

theorem Moves.lift (h : Moves Γ g a d) : Moves (liftHyps .raw Γ) (up g) (up a) (d+1) := by
  refine ⟨h.l.lift .raw,Edge.lift h.s .raw,?_⟩
  have j := h.c.lift .raw
  rw [Compose.weaken,rChildren] at j
  exact j

abbrev twice {s : Kind} (i : Variable F s) := up (up i)
abbrev xSlot (F : Ctx) : Idx (.raw :: .raw :: F) := up .here
abbrev sourceBody (g : C F) (a x y : Idx F) :=
  target (up g) (up a) (up x) (up y) .here
abbrev rowBody (g : C F) (a x y : Idx F) :=
  raw (twice g) (twice a) (twice x) (twice y) (xSlot F) .here
abbrev rowScope (Γ : Assumptions F) (g : C F) (a x y : Idx F) :=
  rowBody g a x y :: liftHyps .raw (sourceBody g a x y :: liftHyps .raw Γ)

theorem inRow {P : Form F} (h : Deduction Γ P k d) (g : C F) (a x y : Idx F) :
    Deduction (rowScope Γ g a x y) ((P.weakenFree Kind.raw).weakenFree Kind.raw) k (d+4) :=
  (((h.lift .raw).weaken _).lift .raw).weaken _

theorem Moves.inRow (h : Moves Γ g a d) (x y : Idx F) :
    Moves (rowScope Γ g a x y) (twice g) (twice a) (d+4) :=
  (h.lift.weaken _).lift.weaken _

theorem useRow {P : Form F} (h : D Γ (stored g a x y) d)
    (rp : formulaRank P ≤ 256)
    (body : D (rowScope Γ g a x y) ((P.weakenFree Kind.raw).weakenFree Kind.raw) e) :
    D Γ P (max d e + 8) := by
  let Δ := sourceBody g a x y :: liftHyps .raw Γ
  have m : Deduction Δ (sourceBody g a x y) 0 0 := .hyp .here
  have inner : D Δ (P.weakenFree Kind.raw) (e+4) := by
    apply (m.exE (b:=rowBody g a x y) (q:=P.weakenFree Kind.raw) body).enlarge _ (by omega)
    have r : formulaRank (rowBody g a x y) ≤ 18 := rankRaw ..
    rw [formulaRank_weaken]; unfold K; omega
  apply (h.exE (b:=sourceBody g a x y) (q:=P) inner).enlarge _ (by omega)
  have r : formulaRank (sourceBody g a x y) ≤ 18 := rankTarget ..
  unfold K; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
