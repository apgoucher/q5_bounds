import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerComparison
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStage
import Q5Bounds.Q5.Lower.Frontend.CodeJointHeadChoice

/-! # Two levels for the ambient Power Set construction

The first level retains the whole good-head hypothesis and a bound
on the original set of rows. The second level just needs to be higher.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open CodeInduction.ForcedFinish
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (activeDepth)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)
namespace Power
variable {b : Fin n}

open SetArithmetic (three)
open Order.Compose (sub iffF)
variable {J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

variable {θ q0 H : Fin n}
namespace Recode

open GraphKit.Orders (regularF)
open Source.Forcing.Realize (goodHead)
open Order.Compose (bounded renBounded renReg ordOfReg trans)
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.size Order.Given.left
  Order.Given.right Order.Given.split Order.space from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private Head.above Head.chosen from Q5Bounds.Q5.Lower.Frontend.CodeJointHeadChoice
open private Union.above Union.install Union.offer Union.opening
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff

variable {β : Fin n}
def good (θ : Fin n) := rename (fun _ => θ) goodHead

theorem carryGood (i : Force.extend f Γ Δ) (h : Pf Γ (good θ) d) :
    Pf Δ (good (f θ)) d := by
  have b := carry i h
  rw [good,Line.rename_comp] at b
  exact b

theorem withHead (a : CheckRank.Frame Γ κ L)
    (co : Pf Γ (Head.cofinal κ) 48) (l : Pf Γ (.mem β κ) 24)
    (b : Pf Γ (bounded u β) 24)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ θ H, CheckRank.Frame Δ θ H →
      Pf Δ (.mem θ (f κ)) 24 → Pf Δ (.mem (f u) H) 512 →
      Pf Δ (.mem (f β) θ) 24 → Pf Δ (good θ) 48 → Pf Δ .bot d) :
    Pf Γ .bot (d+2^110) := by
  have u₀ := Head.above co l
  let B := Head.chosen β.succ 0 κ.succ
  let Δ := B :: Γ.map (rename Fin.succ)
  have size := Order.Given.size u₀
  rw [depth_ex] at size
  have v : Order.Given Δ B 0 := Order.Given.mk (get List.mem_cons_self) ((Nat.le_add_right _ 3).trans size)
  have k := Order.added B Γ
  have bc := Order.Given.pf (Order.Given.left (Order.Given.right v))
  have gh : Pf Δ (good 0) 48 := Order.Given.pf (Order.Given.right (Order.Given.right v))
  have head := Order.Given.left (Order.Given.split (Order.Given.right (Order.Given.right v)))
  have r : Pf Δ (regularF 0) 96 := Order.Given.pf (Order.Given.left (Order.Given.split head))
  have lt := Order.Given.pf (Order.Given.left v)
  have j := Force.addContext Δ (regularF 0)
  have kj := comp k j
  have b' := carry kj b
  rw [renBounded] at b'
  have bad := Union.install (θ:=0) (β:=β.succ) (κ:=κ.succ)
    (x:=u.succ) (d:=d) (a.map kj) (get List.mem_cons_self) (carry j bc)
    (carry j lt) b' (by
      intro m Ξ f i H F sm hu
      exact body (comp kj i) (f 0) H F sm hu (carry (comp j i) lt) (carryGood (comp j i) gh))
  have res := (Order.Given.pf u₀).exE (q:=.bot) (bad.inlineProof r)
    (Order.space (Order.Given.size u₀)) (of_decide_eq_true rfl)
  exact pad res (by omega)

theorem withUpper (a : CheckRank.Frame Γ κ L)
    (lim : Pf Γ (Head.limitAt κ) 0) (sm : Pf Γ (.mem θ κ) 24)
    (lt : Pf Γ (.mem β θ) 24) (b : Pf Γ (bounded u β) 24)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ γ J, CheckRank.Frame Δ γ J →
      Pf Δ (.mem γ (f κ)) 24 → Pf Δ (.mem (f u) J) 512 →
      Pf Δ (.mem (f θ) γ) 24 → Pf Δ .bot d) :
    Pf Γ .bot (d+2^110) := by
  have r := Union.above lim sm
  have j := Union.opening r
  let B := regularF (0 : Fin (n+1))
  have reg : Pf (B :: Union.offer θ.succ 0 κ.succ :: Γ.map (rename Fin.succ)) B 24 :=
    get List.mem_cons_self
  have lifted := trans (ordOfReg reg) (Order.extra B r.opened.left.pf)
    (Order.extra B (carry j lt))
  have lift := lifted.inlineProof r.opened.right.right.pf
  let P := HF.Formula.mem β.succ (0 : Fin (n+1))
  have k := Force.addContext (Union.offer θ.succ 0 κ.succ :: Γ.map (rename Fin.succ)) P
  have jk := comp j k
  have b' := carry jk b
  rw [renBounded] at b'
  have bad := Union.install (θ:=0) (β:=β.succ) (κ:=κ.succ)
    (x:=u.succ) (d:=d) (a.map jk) (carry k r.opened.right.right.pf)
    (carry k r.opened.right.left.pf) (get List.mem_cons_self) b' (by
      intro m Ξ f i J F sm hu
      exact body (comp jk i) (f 0) J F sm hu (carry (comp k i) r.opened.left.pf))
  have res := r.elim (p:=.bot) (done (bad.inlineProof lift)) (of_decide_eq_true rfl)
  exact pad res (by omega)

open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts

/-- The common deciding refinement is needed only at a head with
the original rank bound and the full order and choice witnesses. -/
def AtHead (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ {u β θ H},
    Union.Stage Γ α u θ H → Pf Γ (.mem β θ) 24 →
    Pf Γ (bounded u β) 24 → Pf Γ (good θ) 48 →
    Uniform Γ (targetSite α) u H

private theorem stageAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M)
    (O : Order.Frame Γ (α 11) (α 14) (α 15))
    (low : CheckRank.Frame Γ θ H) (sm : Pf Γ (.mem θ (α 6)) 24)
    (mem : Pf Γ (.mem u H) 512) (live : Pf Γ (named (targetSite α) u) 512)
    (body : ∀ {Δ}, Force.extend id Γ Δ → Union.Stage Δ α u θ H → Pf Δ .bot d) :
    Pf Γ .bot (d+78) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have hi := trans (ordOfReg un.data.high.reg) un.data.rise sm
  let R := HF.Formula.mem θ (α 11)
  have i := Force.addContext Γ R
  have r := comp e i
  have t := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) r)
  have st : Union.Stage (R :: Γ) α u θ H := ⟨low.map i,Order.extra R sm,
    get List.mem_cons_self,Order.extra R mem,Order.extra R live,O.map i,t.pair,
    DecoderArithmetic.Values.closedMap i (Union.projectionLaw e),NumberCases.obtainZero t.nums.seed⟩
  exact pad ((body i st).inlineProof hi) (by omega)

private theorem carryBound (i : Force.extend f Γ Δ) (b : Pf Γ (bounded u β) d) :
    Pf Δ (bounded (f u) (f β)) d := by
  have h := carry i b
  rw [renBounded] at h
  exact h

attribute [local irreducible] good Order.Compose.bounded

private theorem bothStages (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M)
    (O : Order.Frame Γ (α 11) (α 14) (α 15))
    (lim : Pf Γ (Head.limitAt (α 6)) 0)
    (co : Pf Γ (Head.cofinal (α 6)) 48)
    (mem : Pf Γ (.mem u (α 12)) 24)
    (live : Pf Γ (named (targetSite α) u) 512)
    (run : AtHead Ω)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ θ H γ J, Union.Stage Δ (f ∘ α) (f u) θ H →
      Union.Stage Δ (f ∘ α) (f u) γ J → Pf Δ (.mem θ γ) 24 →
      Uniform Δ (targetSite (f ∘ α)) (f u) H → Pf Δ .bot d) :
    Pf Γ .bot (d+2^120) := by
  have l := un.data.low.bound mem
  have i := Union.opening l
  have sel := withHead (β:=0) (u:=u.succ) (d:=d+156+2^110)
    (un.data.low.map i) (Head.carryCofinal i co)
    l.opened.left.pf l.opened.right.pf (by
      intro m Δ f j θ H F lt hu k gh
      have ij := comp i j
      have lim' := carry ij lim
      rw [Head.limitAt,Line.rename_comp] at lim'
      have b := carryBound j l.opened.right.pf
      refine withUpper (d:=d+156) (un.data.low.map ij) lim' lt k b ?_
      intro o Ξ g h γ J G sm hj rise
      have r := comp ij h
      have un' := un.map r
      refine stageAt (d:=d+78) (comp e r) un' (O.map r) (F.map h) (carry h lt)
        (carry h hu) (carry r live) ?_
      intro A a first
      have ra := comp r a
      refine stageAt (d:=d) (comp e ra) (un.map ra) (O.map ra) (G.map a)
        (carry a sm) (carry a hj) (carry ra live) ?_
      intro B b' second
      have ab := comp a b'
      have r' := comp r ab
      have h' := comp h ab
      have st := first.map b'
      have lift := carry h' k
      have liftb := carryBound h' b
      have liftg := carryGood h' gh
      exact body r' _ _ _ _ st second (carry ab rise)
        (run (comp e r') (un.map r') st lift liftb liftg))
  exact pad (l.elim (p:=.bot) (done sel) (of_decide_eq_true rfl)) (by omega)

theorem selections (run : AtHead Ω) : Selections Ω := by
  intro n Γ α e U W M un u low body
  have c : Pf Γ (Head.cofinal (α 6)) 144 := Head.carryCofinal (b:=6) e
    (Prepared.Bearing.HeadSite.facts (target (site Ω))).firstCofinal
  refine pad (Union.withOrder (d:=2^250+2^130) e un.data.low.ground.equality ?_) (by decide)
  intro Δ i lim O
  let P := HF.Formula.mem u (α 12)
  let Q := named (targetSite α) u
  let R := Head.cofinal (α 6)
  let Ξ := R :: Q :: P :: Δ
  have j : Force.extend id Δ Ξ :=
    Atoms.EqLogic.keep fun _ g => .tail _ (.tail _ (.tail _ g))
  have ij : Force.extend id Γ Ξ := comp i j
  have co : Pf Ξ R 48 := get List.mem_cons_self
  have e' := comp e ij
  have t' := un.map ij
  have b := bothStages (Ω:=Ω) (Γ:=Ξ) (u:=u) (α:=α) (d:=2^250+96)
    e' t' (O.map j) (Order.extra R (Order.extra Q (Order.extra P lim))) co
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self)) run
    (fun k => body (comp ij k))
  have live : Pf Δ Q (57+2^120) := carry i low.live
  have mem : Pf Δ P (57+2^120) := carry i low.low
  have cf₀ := Head.carryCofinal i c
  have cf : Pf Δ R 144 := cf₀
  exact pad (((b.inlineProof (Order.extra Q (Order.extra P cf))).inlineProof
    (Order.extra P live)).inlineProof mem) (by decide)

theorem ofDecision (paid : closedAtInput rule.sentence ∈ Ω) (run : AtHead Ω) :
    Power.Recode Ω :=
  ofSelections paid (selections run)

end Recode
end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
