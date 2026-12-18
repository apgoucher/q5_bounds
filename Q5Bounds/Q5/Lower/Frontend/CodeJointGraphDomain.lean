import Q5Bounds.Q5.Lower.Frontend.CodeTotalBoth
import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryDirect
import Q5Bounds.Q5.Lower.Frontend.CodeJointGraphClose
import Q5Bounds.Q5.Lower.Frontend.CodeJointLive
import Q5Bounds.Q5.Lower.Frontend.CodePermutationRead
import Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseLayer
import Q5Bounds.Q5.Lower.Frontend.CodeGroundActions

/-! # Domain bounds and universal introduction at the two graph equations -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
open Order.Compose (Hit Goal done)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q t z b c L M F H S : Fin n}

open Order.Compose (up memOfIn ordOfReg)
open Greatest.Permutation (Target graph readEntry reportSmall carryGraph)
open GraphKit.Orders (dep_relation)
open Greatest.Permutation.Reverse (symmetric reverseAt reverseUse)
variable {W κ U J D A : Fin n} {τ : Target}

theorem carrierMember (data : FamilySite.Data Γ w W κ U b M)
    (ord : Order.Frame Γ b w.carrier w.order)
    (v : HF.Formula.mem p w.carrier ∈ Γ) : Pf Γ (.mem p M) (2^102) := by
  let R := Order.record 0 b.succ p.succ p.succ
  have i := Order.added R Γ
  have z : Hit Γ (ex R) 160 :=
    ⟨ord.diagonal p v, (dep_relation b p p).trans (by decide)⟩
  have l := (data.map i).high
  have x := memOfIn (l.ground.uniformAt (ordOfReg l.reg)) l.lev z.opened.right.left.pf
  exact pad (z.elim (p:=.mem p M) (done x) (by rw [depth]; decide)) (by decide)

/-- All slots refer to one fixed graph, in each extended context. -/
def Keeps (Γ : List (HF.Formula n)) (J D : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x y, Pf Δ (entry (f J) x y) 0 → Pf Δ (.mem x (f D)) 0 → Pf Δ (.mem y (f D)) (34*T)

open Greatest.Permutation.Total (conclusion conclusionSmall atLevel renAt result)
theorem pairsOfLevel (high : CheckRank.Frame Γ b M) (v : Pf Γ (atLevel J b) (2^235))
    (E : Order.EqEnv Γ)
    (h : Pf Γ (graph τ J M A) 0) (back : Pf Γ (symmetric J) 0) : Goal Γ (pairsOn M J) (34*T+90) := by
  unfold pairsOn
  apply Goal.raise (d:=max (34*T+2+4) (34*T+48+2+4+4)+24) _ (by decide)
  apply Goal.leftRight
  · apply Goal.all
    apply Goal.imp
    have i := Order.added (.mem 0 M.succ) Γ
    have k := carry i v
    rw [renAt] at k
    exact done (pad (result (x:=0) (high.map i) k (get List.mem_cons_self)) (by decide))
  · apply Goal.all
    apply Goal.all
    apply Goal.imp
    let R := entry J.succ.succ 1 0
    let Δ := R :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
    have i := comp (Order.Compose.up Γ) (Order.added R _)
    have k : Pf Δ R 0 := get List.mem_cons_self
    have y := readEntry (E.map i) (carryGraph i h) (x:=1) (y:=0) (pad k (by decide))
    have rep := Hit.mk y ((reportSmall ..).trans (by decide))
    have u : Pf Δ (symmetric J.succ.succ) 0 := carry i back
    have l : Pf Δ (reverseAt J.succ.succ 1) 2 :=
      (u.allE 1).enlarge (of_decide_eq_true rfl) le_rfl
    have r := reverseUse l (y:=0) k
    exact ((done rep.left.pf).leftRight ((done rep.right.left.pf).leftRight
      (done r))).raise (by decide)

theorem Keeps.keeps (a : Keeps Γ J D)
    (sub : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x, HF.Formula.mem x (f D) ∈ Δ → Pf Δ (.mem x (f M)) (2^102)) :
    Goal Γ (preserves M J D) (34*T+50) := by
  unfold preserves
  apply Goal.raise (d:=max (2^102+2+4) (34*T+2+2+4+4)+24) _ (by decide)
  apply Goal.leftRight
  · apply Goal.all
    apply Goal.imp
    exact done (sub (Order.added (.mem 0 D.succ) Γ) 0 List.mem_cons_self)
  · apply Goal.all
    apply Goal.all
    apply Goal.imp
    apply Goal.imp
    let R := entry J.succ.succ 1 0
    have i := comp (Order.Compose.up Γ) (Order.added R _)
    have j := comp i (addContext _ (.mem 1 D.succ.succ))
    exact done (a j 1 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self))

structure GraphChecks (Γ : List (HF.Formula n)) (w : Site n) (p t F H : Fin n) : Prop where
  conditions : Keeps Γ F w.carrier
  names : Keeps Γ H w.names
  edges : Pf Γ (preservesOrder w F) (34*T)
  active : Pf Γ (preservesActive w F H) (34*T+482)
  meet : MeetImage Γ w F p t

open private ruleDepth from Q5Bounds.Q5.Lower.Frontend.CodeJointGraphClose

theorem GraphChecks.facts (v : GraphChecks Γ w p t F H)
    (data : FamilySite.Data Γ w W κ U b M) (ord : Order.Frame Γ b w.carrier w.order)
    (a : Pf Γ (graph .condition F M S) 0) (h : Pf Γ (graph .name H M F) 0)
    (levels : Pf Γ (conclusion F H b) (2^234+102)) :
    Pf Γ (symmetric F) 0 → Pf Γ (symmetric H) 0 → Pf Γ (fixes H L) (35*T) → GraphFacts Γ w M L p t F H := by
  intro rf rh fixed
  refine ⟨?_, fixed, v.meet⟩
  have r := Hit.mk levels ((conclusionSmall ..).trans (by decide))
  have both := (pairsOfLevel data.high (pad r.left.pf (by decide)) data.high.ground.equality a rf).leftRight
    ((pairsOfLevel data.high (pad r.right.pf (by decide)) data.high.ground.equality h rh).leftRight
    ((Keeps.keeps (J:=F) (D:=w.carrier) (M:=M) v.conditions (fun i _ m => carrierMember (data.map i) (ord.map i) m)).leftRight
    ((Keeps.keeps (J:=H) (D:=w.names) (M:=M) v.names (fun i x m => pad (Live.toHigh (data.map i) (g:=x) (get m)) (by decide))).leftRight
    ((done v.edges).leftRight (done v.active)))))
  exact pad (both (ruleDepth w M F H)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
