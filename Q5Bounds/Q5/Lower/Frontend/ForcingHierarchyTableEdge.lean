import Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTable
import Q5Bounds.Q5.Lower.Frontend.CodeRowRankLevel

/-! # The order relation is bounded by the second power of the level -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead
open Q5Bounds.Q5.Lower GraphKit
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source (Deduction)
open GraphKit.Orders (setF carrierF edgeF relationF dep_relation inLevelF dep_in)
open SetArithmetic (rename two three)
open Line.Ground (inductionF)
open Force (K Pf get pad ap)
open Q5Bounds.Frontend.SetProof.Order (extra closed)
open Order.Compose (level uniform Hit memOfIn)
open Q5Bounds.Theory (ordinalFormula)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n d e : Nat} {Γ : List (HF.Formula n)} {P : HF.Formula 2} {s x y L : Fin n}

open Order.Compose (iffF sub)
variable {A B z : Fin n}

def pow (A B : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 B.succ) (sub 0 A.succ))

private theorem doubleMem (E : Order.EqEnv Γ)
    (a : Pf Γ (pow A B) 0) (h : Pf Γ (doubleton x y z) 48)
    (i : Pf Γ (.mem x A) d) (j : Pf Γ (.mem y A) d) :
    Pf Γ (.mem z B) (max d 80 + 41) := by
  have u := Order.Compose.Rank.subsetDouble E h i j
  have f : Hit Γ (iffF (.mem z B) (sub z A)) 2 :=
    (Hit.mk a (of_decide_eq_true rfl)).atSlot z
  exact pad (ap f.right.pf u) (by omega)

private theorem pairMem (E : Order.EqEnv Γ)
    (a : Pf Γ (pow L A) 0) (b : Pf Γ (pow A B) 0)
    (h : Hit Γ (ordered x y z) 24)
    (i : Pf Γ (.mem x L) d) (j : Pf Γ (.mem y L) d) :
    Pf Γ (.mem z B) (max d 80 + 178) := by
  let q := andF (doubleton x.succ.succ x.succ.succ 1)
    (andF (doubleton x.succ.succ y.succ.succ 0) (doubleton 1 0 z.succ.succ))
  have t : Hit Γ (ex (ex q)) 24 := h
  have k := Force.comp (Order.added (ex q) Γ) (Order.added q _)
  have u := t.opened.opened
  have ea := E.map k
  have l := Force.carry k a
  have r := Force.carry k b
  have f := Force.carry k i
  have g := Force.carry k j
  have left := doubleMem (A:=L.succ.succ) (B:=A.succ.succ)
    (x:=x.succ.succ) (y:=x.succ.succ) (z:=1) ea l (pad u.left.pf (by decide)) f f
  have right := doubleMem (A:=L.succ.succ) (B:=A.succ.succ)
    (x:=x.succ.succ) (y:=y.succ.succ) (z:=0) ea l u.right.left.pf f g
  have hit := doubleMem (A:=A.succ.succ) (B:=B.succ.succ) ea r u.right.right.pf left right
  have e := t.opened.pf.exE (q:=.mem z.succ B.succ) hit
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (t.pf.exE (q:=.mem z B) e (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

private theorem edgeMem (E : Order.EqEnv Γ)
    (a : Pf Γ (pow L A) 0) (b : Pf Γ (pow A B) 0)
    (u : Hit Γ (uniform s) (2^100+3)) (l : Pf Γ (level s L) 0)
    (p : Pf Γ (rename (two z s) edgeF) 0) :
    Pf Γ (.mem z B) (2^100+407) := by
  rw [Order.renameEdge] at p
  let q := Order.body s z
  have t := Hit.mk p (Order.bodyDepth s z |>.trans (by decide : 420 ≤ 430))
  have k := Force.comp (Order.added (ex q) Γ) (Order.added q _)
  have v := t.opened.opened
  have e := u.map k
  have m := Force.carry k l
  rw [Order.Compose.renUniform] at e
  rw [Order.Compose.renLevel] at m
  have i := memOfIn e m (inFirst v.right.left.pf)
  have j := memOfIn e m (inFirst v.right.right.pf)
  have h := pairMem (L:=L.succ.succ) (A:=A.succ.succ) (B:=B.succ.succ) (E.map k)
    (Force.carry k a) (Force.carry k b) v.left i j
  have f := t.opened.pf.exE (q:=.mem z.succ B.succ) h
    (Order.room t.opened.size) (of_decide_eq_true rfl)
  exact pad (t.pf.exE (q:=.mem z B) f (Order.room t.size) (of_decide_eq_true rfl)) (by decide)

theorem edgeExists (E : Order.EqEnv Γ)
    (ind : closed n hierarchyLaw ∈ Γ) (schema : closed n (PathSeparate.sepF edgeF) ∈ Γ)
    (o : Pf Γ (ordinalFormula s) 0) (l : Pf Γ (level s L) 0)
    (a : Pf Γ (pow L A) 0) (b : Pf Γ (pow A B) 0) :
    Pf Γ (table edgeF s) (2^100+587) := by
  let p := rename (two 0 s.succ) edgeF
  have i := Order.added p Γ
  have u := (levelUniform ind o).map i
  have v := Force.carry i l
  rw [Order.Compose.renUniform] at u
  rw [Order.Compose.renLevel] at v
  have m := edgeMem (s:=s.succ) (L:=L.succ) (z:=0) (A:=A.succ) (B:=B.succ) (E.map i)
    (Force.carry i a) (Force.carry i b) u v (get (.head _))
  have t : Pf Γ (boundedBySet edgeF s B) (2^100+413) := by
    apply m.impI.allI.enlarge _ le_rfl
    have h : depth p ≤ 420 := (depth_rename _ _).le.trans Orders.dep_edge
    simp only [K,price,depth]
    omega
  exact tableOfBound Orders.dep_edge schema t

def powerLaw := PureZFCore.sentence .powerSet

private theorem makePower (h : closed n powerLaw ∈ Γ) (x : Fin n) :
    Pf Γ (ex (pow x.succ 0)) 2 := by
  have g : Pf Γ (.all (ex (pow 1 0))) 0 := get h
  exact (g.allE x).enlarge (of_decide_eq_true rfl) le_rfl

private theorem keepClosed {m : Nat} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} (h : Force.extend f Γ Δ) {p : HF.Formula 0}
    (i : closed n p ∈ Γ) : closed m p ∈ Δ := by
  have q := h _ i
  rw [closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
    from funext fun i => i.elim0] at q
  exact q

theorem edgeOfPower (E : Order.EqEnv Γ)
    (ind : closed n hierarchyLaw ∈ Γ) (schema : closed n (PathSeparate.sepF edgeF) ∈ Γ)
    (p : closed n powerLaw ∈ Γ)
    (o : Pf Γ (ordinalFormula s) 0) (l : Pf Γ (level s L) 0) :
    Pf Γ (table edgeF s) (2^100+683) := by
  let f := pow L.succ 0
  let j := Order.added f Γ
  let q := pow (1 : Fin (n+2)) 0
  let k := Force.comp j (Order.added q _)
  have h := makePower p L
  have z := makePower (keepClosed j p) 0
  have y := Force.carry k l
  rw [Order.Compose.renLevel] at y
  have a : Pf (q :: (f :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (pow L.succ.succ 1) 0 :=
    get (.tail _ (.head _))
  have b := edgeExists (s:=s.succ.succ) (L:=L.succ.succ) (B:=0) (E.map k)
    (keepClosed k ind) (keepClosed k schema) (Force.carry k o) y a (get (.head _))
  have eq (i : Fin n) : rename Fin.succ (table edgeF i) = table edgeF i.succ := by
    rw [table,Line.rename_comp]
    rfl
  have eq' : rename Fin.succ (table edgeF s.succ) = table edgeF s.succ.succ := by
    rw [table,Line.rename_comp]
    rfl
  have small {m : Nat} (i : Fin m) : price (table edgeF i) + 64 ≤ K := by
    apply room
    rw [table,depth_rename,depth_ex]
    have r := Orders.dep_set edgeF Orders.dep_edge
    omega
  have t := z.exE (q:=table edgeF s.succ) (e:=2^100+587)
    (by rw [eq']; exact b) (of_decide_eq_true rfl) (small _)
  exact h.exE (q:=table edgeF s) (e:=2^100+635) (by rw [eq]; exact t)
    (of_decide_eq_true rfl) (small _)

open private closedTwice from Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTable

def edgeSentence : HF.Formula 0 :=
  .all (.all ((ordinalFormula 0).imp ((level 0 1).imp (table edgeF 0))))

private def edgeInputs :=
  hierarchyLaw :: PathSeparate.sepF edgeF :: powerLaw :: RawSeparate.laws

private theorem genEdge {u v w : HF.Formula 2}
    (x : depth u ≤ 40) (y : depth v ≤ 47) (z : depth w ≤ 433)
    (body : ∀ {Δ : List (HF.Formula 2)}, Order.EqEnv Δ →
      closed 2 hierarchyLaw ∈ Δ → closed 2 (PathSeparate.sepF edgeF) ∈ Δ →
      closed 2 powerLaw ∈ Δ → Pf Δ u 0 → Pf Δ v 0 → Pf Δ w (2^100+683)) :
    Pf edgeInputs (.all (.all (u.imp (v.imp w)))) (2^100+695) := by
  let Δ := v :: u :: (edgeInputs.map (rename Fin.succ)).map (rename Fin.succ)
  have r (p) (i : p ∈ edgeInputs) : closed 2 p ∈ Δ := by
    rw [← closedTwice]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem i)))
  have b (p) (i : p ∈ RawSeparate.laws) := r p (.tail _ (.tail _ (.tail _ i)))
  have eq : Order.EqEnv Δ :=
    ⟨b _ (.head _), b _ (.tail _ (.head _)), b _ (.tail _ (.tail _ (.head _))),
      b _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
  have h := body eq (r _ (.head _)) (r _ (.tail _ (.head _)))
    (r _ (.tail _ (.tail _ (.head _)))) (get (.tail _ (.head _))) (get (.head _))
  apply h.impI.impI.allI.allI.enlarge _ le_rfl
  simp only [price,K,depth]
  omega

private theorem introduceEdge : Pf edgeInputs edgeSentence (2^100+695) := by
  have s : depth (table edgeF (0 : Fin 2)) ≤ 433 := by
    rw [table,depth_rename,depth_ex]
    exact Nat.add_le_add_right (Orders.dep_set _ Orders.dep_edge) _
  exact genEdge (Order.Compose.ordDepth (0 : Fin 2)) (Order.Compose.levelDepth 0 1) s
    (fun h i j p a b => edgeOfPower h i j p a b)

open Source.Forcing.Realize.Critical (context)

theorem edgeGround :
    Deduction context (ambient edgeSentence Fin.elim0) K (2^253 + 4636 + (2^100+695)) := by
  have supply : Supply context Fin.elim0 edgeInputs K (2^253 + 4636) := by
    refine ⟨fun i => i.elim0,?_⟩
    intro p hp
    rw [Line.read_ambient]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (inductionGround Order.Compose.Q
        (Order.Compose.Qdepth.trans (by decide))).enlarge (by decide) le_rfl
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (PathSeparate.sepGround edgeF (by decide)
        (Orders.dep_edge.trans (by decide))).enlarge (by decide) (by decide)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Power.ground.enlarge (by decide) (by decide)
    exact (RawSeparate.startLaws p hp).enlarge (by decide) (by decide)
  have h := introduceEdge.transport le_rfl supply
  rw [Line.read_ambient] at h
  exact h

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead
end
