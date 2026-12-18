import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionDomain
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryReply
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortSupply

/-! # Using the old totality at the condition where the history was obtained

The check of the selected predecessor is active at that very condition.
Its membership and the supplied history discharge the two implications
before either existential or conjunction needs a refinement. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open Force (Pf Site K pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_ex depth_rename)
open HeadForcing.Dependent (Link History openEx)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt carryEq carryActive)
open Foundation (carryMem)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {α : Fin 7 → Fin n}
  {w : Site n} {p q η B T t x a i u r h C C' B' r' x' : Fin n}
  {U E W R L Y κ l z v y X V : Fin n}

open Q5Bounds.Choice (seqFormula)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent

theorem Scope.nextValue (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (vh : Pf Γ (.mem h C) 512) (hq : Pf Γ (entry B h q) (2^239))
    (lt : Pf Γ (.mem a η) 0) (ci : Pf Γ (checkAt i a) 0)
    (seq : Pf Γ (History ⟨C,B,q⟩ h i x u) (2^248))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ h' y, Pf Δ (.mem h' (f C)) 512 → Pf Δ (entry (f B) h' (f h)) (2^239) →
        Pf Δ (memAt ⟨f C,f B,f q⟩ h' y (f x)) (2^244+4) →
        Pf Δ (Link ⟨f C,f B,f q⟩ h' (f r) (f u) y) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^248)+1000) := by
  let w : Site n := ⟨C,B,q⟩
  have valid : Pf Γ (Force.valid w h) 512 := vh
  have k := s.early
  have ct : Pf Γ (checkAt t η) 512 := pad s.old.check (by decide)
  have live := Decide.Graph.realiseAt w h k.E k.pair k.zero k.uniq ct (pad lt (by decide))
    (pad ci (by decide))
  let ρ : Fin 4 → Fin n := Fin.cases i (three r x t)
  have mem : Pf Γ (tr h C B ρ (.mem 0 3)) (2^245) :=
    pad (Decide.childMember k.A valid live) (by decide)
  have tot := s.pieces.total
  unfold Q5Bounds.Choice.total at tot
  have first := applyAt (by decide +kernel) (everyAt (by decide +kernel) tot i) vh hq mem
  have hist : Pf Γ (tr h C B (Fin.cases u ρ) (seqFormula 0 1 3)) (2^248) := by
    rw [show seqFormula (0:Fin 5) 1 3 = rename (three 0 1 3) (seqFormula 0 1 2) by rfl,
      reindex,SetArithmetic.three_map]
    exact seq
  have last := applyAt (by decide +kernel) (everyAt (by decide +kernel) first u)
    vh (ap (k.O.refl h) valid) hist
  refine pad (openEx (e:=max d (2^248)+300) k.O valid (by decide +kernel) last ?_) (by omega)
  intro m Δ f j b y vb bh row
  have vb' := pad vb (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Normal.takeMember (e:=max d (2^239)+100)
    (j:=(0:Fin 6)) (u:=4) (b:=entry 3 1 0)
    (k.A.map j) (k.O.map j) vb' (by decide +kernel) row ?_) (by omega)
  intro m' Ξ g l c vc cb m₀ link
  have jl := comp j l
  have vc' := pad vc (by decide : 0 ≤ 512)
  have ch := chainJoin (k.O.map jl) (carryValid jl valid) (carryValid (f:=g) (w:=w.map f) l vb')
    vc' cb (carryEdge (f:=g) (w:=w.map f) l bh)
  rw [show entry (3:Fin 6) 1 0 = rename (three 3 1 0) (entry 0 1 2) by rfl,
    reindex,SetArithmetic.three_map] at link
  let P := entry (g (f B)) c (g (f h))
  have inc := comp jl (Force.addContext Ξ P)
  have out := go inc c (g y) (Order.extra P vc')
    (get List.mem_cons_self) (Order.extra P m₀) (Order.extra P link)
  apply (ch.cut out).enlarge _ (by omega)
  exact of_decide_eq_true rfl

/-! A graph output for each literal child follows from the three
ordinary membership edges of a stored row. -/
open Order.Compose (Hit done)
open Measure.Pinned (image)
namespace Recover

private theorem fromPair (c : Initial.Context Γ E W R L Y κ l)
    (g : Order.EqEnv Γ) (base : Pf Γ (image E z) 80)
    (row : Hit Γ (ordered x a z) 24) :
    Pf Γ (image E x) 300 := by
  let P := andF (doubleton x.succ.succ x.succ.succ 1)
    (andF (doubleton x.succ.succ a.succ.succ 0) (doubleton 1 0 z.succ.succ))
  have hit : Hit Γ (ex (ex P)) 24 := row
  have f := comp (Order.added (ex P) Γ) (Order.added P _)
  have k := g.map f
  have outer := k.leftMem hit.opened.opened.right.right.pf
  have inner := k.leftMem (pad hit.opened.opened.left.pf (by decide))
  refine pad (hit.elim (e:=248) ?_ (of_decide_eq_true rfl)) (by decide)
  refine hit.opened.elim (e:=200) ?_
  apply done
  refine pad (openImage (p:=image E.succ.succ x.succ.succ) (h:=129) (E:=E.succ.succ) (x:=z.succ.succ)
    (carry f base) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ j i b edge
  have t := childImage ((c.map f).map i) edge (carry i outer)
  refine openImage (h:=81) (p:=image (j E.succ.succ) (j x.succ.succ)) t
    (of_decide_eq_true rfl) ?_
  intro m' Ξ k l d pr
  exact childImage (((c.map f).map i).map l) pr (carry (comp i l) inner)

private theorem fromRow (c : Initial.Context Γ E W R L Y κ l)
    (g : Order.EqEnv Γ) (base : Pf Γ (entry E u v) 0)
    (row : Pf Γ (entry u x a) 24) :
    Pf Γ (image E x) 350 := by
  let P := andF (ordered x.succ a.succ 0) (.mem 0 u.succ)
  have hit : Hit Γ (ex P) 24 := ⟨row,of_decide_eq_true rfl⟩
  have f := Order.added P Γ
  have t := childImage (u:=u.succ) (v:=v.succ) (c.map f) (carry f base) hit.opened.right.pf
  refine pad (hit.elim (e:=300) ?_ (of_decide_eq_true rfl)) (by decide)
  exact done (fromPair (z:=0) (x:=x.succ) (a:=a.succ) (c.map f) (g.map f) (pad t (by decide)) hit.opened.left)

private theorem liftTag {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

theorem fromActive (c : Initial.Context Γ E W R L Y κ l)
    (g : Order.EqEnv Γ) (base : Pf Γ (entry E u v) 0)
    (act : Pf Γ (Atoms.EqLogic.active w h x u) 512) :
    Pf Γ (image E x) 560 := by
  have hit := Hit.mk act (Order.Compose.small (Atoms.EqLogic.activeDepth ..))
  have i := liftTag hit
  refine hit.elim (e:=350) ?_ (of_decide_eq_true rfl)
  exact done (fromRow (u:=u.succ) (v:=v.succ) (x:=x.succ) (a:=0) (c.map i) (g.map i) (carry i base) hit.opened.left.pf)

end Recover

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end

