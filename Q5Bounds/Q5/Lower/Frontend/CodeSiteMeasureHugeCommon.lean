import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeBound
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardBound

/-! # An old common bound for two old sets -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}

namespace Cross

open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open private atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro
attribute [local irreducible] eqAt
variable {w : Site n} {i j l : Fin r} {G : HF.Formula (r+1)}

namespace High
open private withPairAt withUnionAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeBound

private theorem carried (a : Foundation.Data Γ w) (e : Order.EqEnv Γ)
    (pair : PairRows Γ x y u) (rows : Union.Compress Γ w u z)
    {t : Fin n} (ht : t = x ∨ t = y) :
    Pf Γ (tr w p (two t z) Power.query) (12*T) := by
  unfold Power.query Superhuge.subset
  refine pad (forallI (d:=10*T+20) (by decide) ?_) (by decide)
  intro m Δ f i b _
  refine belowI (d:=10*T+10) (by decide) ?_
  intro l Θ g j q vq _ h
  rw [atomicAt] at h ⊢
  have ij := comp i j
  have D := a.map ij
  refine pad (Decide.regular (σ:=two (g b) (g (f z))) (d:=9*T) D vq
    (.mem 0 1) (by decide) ?_) (by decide)
  intro l' Ξ k' o r vr rq no
  rw [SetArithmetic.two_map] at no
  refine pad (Foundation.witness (k:=8*T+900) (carryMem o h) vr rq ?_) (by decide)
  intro l'' Λ h' h'' s b' vs sr act eq
  have ext := comp ij (comp o h'')
  have d := a.map ext
  have both := (pair.map ext).both (e.map ext) (w.map (h' ∘ k' ∘ g ∘ f)) s
  have outer : Pf Λ (Atoms.EqLogic.active (w.map (h' ∘ k' ∘ g ∘ f)) s
      (h' (k' (g (f t)))) (h' (k' (g (f u))))) 512 := by
    rcases ht with rfl|rfl
    · exact both.1
    · exact both.2
  have yes := rows ext s _ b' vs outer act
  have mem := assignChild d vs (pad yes (by decide)) eq
  exact pad (denyMem vs sr (carryNotMem h'' no) mem) (by decide)

theorem withCommon (s : State Γ α D S) (hx : Pf Γ (.mem x S) T)
    (hy : Pf Γ (.mem y S) T) (p : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Pf Δ (.mem z (f S)) T →
      Pf Δ (tr (targetSite (f ∘ α)) (f p) (two (f x) z) Power.query) (12*T) →
      Pf Δ (tr (targetSite (f ∘ α)) (f p) (two (f y) z) Power.query) (12*T) →
      Pf Δ .bot k) : Pf Γ .bot (max k (6*T)+2^123) := by
  obtain ⟨ps,W,M,L,H,e,u,run,a⟩ := s.high
  let A := HF.Formula.mem x L
  let B := HF.Formula.mem y L
  let C := named (targetSite α) x
  let E := named (targetSite α) y
  let Θ := E :: C :: B :: A :: Γ
  have i : Force.extend id Γ Θ :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ (.tail _ (.tail _ h)))
  have l : Inside Θ (targetSite α) L x (57+2^120) :=
    ⟨get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),get (.tail _ List.mem_cons_self)⟩
  have r : Inside Θ (targetSite α) L y (57+2^120) :=
    ⟨get (.tail _ (.tail _ List.mem_cons_self)),get List.mem_cons_self⟩
  have bad : Pf Θ .bot (max k (4*T)+2^122) := by
    refine pad (withPairAt (d:=max k (4*T)+2^121+200)
      (comp e i) (Upper.move u i) l r ?_) (by unfold T;omega)
    intro m Δ f j b pair low
    have ij := comp i j
    refine pad (withUnionAt (d:=max k (4*T)+10) (comp e ij) (Upper.move u ij) run low ?_)
      (by unfold T;omega)
    intro h Ξ g o z lz rows
    have ext := comp ij o
    let P := HF.Formula.mem z (g (f S))
    have t := Force.addContext Ξ P
    have ft := comp ext t
    have N := (s.map ft).toState.last
    have eq := (a.map ft).data.low.ground.equality
    have pr := pair.map (comp o t)
    have out := go ft z (get List.mem_cons_self)
      (carried N eq pr (rows.map t) (.inl rfl))
      (carried N eq pr (rows.map t) (.inr rfl))
    exact (((a.map ext).old lz).cut out).enlarge (of_decide_eq_true rfl) (by unfold T;omega)
  have left := Cross.inside a hx
  have right := Order.extra A (Cross.inside a hy)
  have first := Order.extra B (Order.extra A (s.live hx))
  have second := Order.extra C (Order.extra B (Order.extra A (s.live hy)))
  apply (left.cut (right.cut (first.cut (second.cut bad)))).enlarge
  · simp only [price,depth,K,Force.named]
    omega
  unfold T
  omega

end High
end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end

/-! # Any map between subsets of a common bound lies in its third power -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross.High.Map
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Theory (transitiveFormula)
open SetArithmetic (rename three)
open Measure (Pr specialize take ap pad)
open Measure.Seed.Support (Env doubletonOut orCases recordF equality)
open Superhuge (subset both)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v t a k l : Fin n}

open private Checked.Card.power Checked.Card.pairIn Checked.Card.includeSub
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardBound

def graphTests : List (HF.Formula 7) :=
  [subset 0 2, subset 1 2, Superhuge.mapOn 3 0 1, rename (three 4 2 0) Power.claim,
    rename (three 5 4 0) Power.claim, rename (three 6 5 0) Power.claim] ++ equality

private theorem includeRow (s : Pr Γ (subset x y) 0) (h : Pr Γ (.mem z x) d) :
    Pr Γ (.mem z y) (d+4) :=
  pad (ap (specialize s z (of_decide_eq_true rfl)) h) (by omega)

private theorem rowIn (h : Env Γ) (l₁ : Pr Γ (Checked.Card.power l u) 0) (l₂ : Pr Γ (Checked.Card.power u v) 0)
    (ak : Pr Γ (subset a l) 0) (kl : Pr Γ (subset k l) 0)
    (row : Pr Γ (ex (ex (recordF z a k))) 80) : Pr Γ (.mem z v) 612 := by
  let body := recordF z a k
  let Δ := ex body :: Γ.map (rename Fin.succ)
  let Θ := body :: Δ.map (rename Fin.succ)
  have E : Env Θ := (h.next (ex body)).next body
  have lift {P : HF.Formula n} (p : Pr Γ P 0) :
      Pr Θ (rename Fin.succ (rename Fin.succ P)) 0 :=
    Order.AtRank.extra body ((Order.AtRank.extra (ex body) (p.subst Fin.succ)).subst Fin.succ)
  have lo : Pr Θ (Checked.Card.power l.succ.succ u.succ.succ) 0 := lift l₁
  have hi : Pr Θ (Checked.Card.power u.succ.succ v.succ.succ) 0 := lift l₂
  have ka : Pr Θ (subset a.succ.succ l.succ.succ) 0 := lift ak
  have lk : Pr Θ (subset k.succ.succ l.succ.succ) 0 := lift kl
  have raw : Pr Θ (recordF z a k) 0 := take List.mem_cons_self
  unfold recordF at raw
  have rest := raw.right (of_decide_eq_true rfl)
  have xl := includeRow ka (raw.left (of_decide_eq_true rfl))
  have yl := includeRow lk (rest.left (of_decide_eq_true rfl))
  have result := Checked.Card.pairIn E lo hi (pad xl (by decide)) (pad yl (by decide))
    (rest.right (of_decide_eq_true rfl))
  have raw' : Pr Δ (ex body) 0 := take List.mem_cons_self
  have out : Pr Δ (.mem z.succ v.succ) 564 :=
    raw'.exE result (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact row.exE (q:=.mem z v) out (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem graphBound : Pr graphTests (.mem 3 6) 4000 := by
  have E : Env graphTests :=
    ⟨List.mem_append_right _ List.mem_cons_self,
     List.mem_append_right _ (.tail _ List.mem_cons_self),
     List.mem_append_right _ (.tail _ (.tail _ List.mem_cons_self)),
     List.mem_append_right _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))⟩
  have ak : Pr graphTests (subset 0 2) 0 := take List.mem_cons_self
  have kl : Pr graphTests (subset 1 2) 0 :=
    take (.tail _ List.mem_cons_self)
  have fn : Pr graphTests (Superhuge.mapOn 3 0 1) 0 :=
    take (.tail _ (.tail _ List.mem_cons_self))
  have p₁ : Pr graphTests (Checked.Card.power 2 4) 0 :=
    take (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have p₂ : Pr graphTests (Checked.Card.power 4 5) 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have p₃ : Pr graphTests (Checked.Card.power 5 6) 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  unfold Superhuge.mapOn at fn
  have rows : Pr graphTests (.all (.imp (.mem 0 4) (ex (ex (recordF 0 1 2))))) 72 :=
    Measure.pad ((fn.right (by decide +kernel)).right (by decide +kernel)) (by decide)
  let hit := HF.Formula.mem (0 : Fin 8) 4
  let Δ := hit :: graphTests.map (rename Fin.succ)
  have lift {P : HF.Formula 7} (h : Pr graphTests P 0) : Pr Δ (rename Fin.succ P) 0 :=
    Order.AtRank.extra hit (h.subst Fin.succ)
  have recd : Pr Δ (ex (ex (recordF 0 1 2))) 80 := by
    have atRow := rows.fresh.enlarge (show _ ≤ Measure.R by decide +kernel) le_rfl
    exact pad (ap (Order.AtRank.extra hit atRow) (take (d:=0) List.mem_cons_self)) (by decide)
  have part : Pr Δ (.mem 0 6) 612 := rowIn (l:=3) (u:=5) (a:=1) (k:=2) (E.next hit)
    (lift p₁) (lift p₂) (lift ak) (lift kl) recd
  have sub : Pr graphTests (subset 3 5) 618 := part.impI.allI.enlarge (by decide) le_rfl
  exact pad (Checked.Card.includeSub p₃ sub) (by decide)

/-! ## Forcing the graph bound at the same seven names -/
open GraphKit (depth)
open Force (Pf T Site tr Bundle)
open Q5Bounds.Frontend.SetProof.Order (closed)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
variable {h : Nat} {w : Site n} {ρ : Fin 7 → Fin n} {p : Fin n}

attribute [local irreducible] Force.tr

private theorem literalLaw {q : HF.Formula 0} (a : Pf Γ (tr w p Fin.elim0 q) h) :
    Pf Γ (tr w p ρ (closed 7 q)) h := by
  rw [closed,Force.trRename,show ρ ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Fin n)
    from funext (fun i => i.elim0)]
  exact a

private theorem room : ∀ q ∈ graphTests, depth q ≤ 2^220 := by
  simp only [graphTests,equality,List.cons_append,List.nil_append,List.forall_mem_cons,
    List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

theorem boundAt (A : Foundation.Data Γ w) (C : Decide.NameClosure Γ w)
    (v : Pf Γ (Force.valid w p) T) (names : ∀ j, Pf Γ (Force.named w (ρ j)) T)
    (left : Pf Γ (tr w p ρ (subset 0 2)) (60*T))
    (right : Pf Γ (tr w p ρ (subset 1 2)) (60*T))
    (fn : Pf Γ (tr w p ρ (Superhuge.mapOn 3 0 1)) (60*T))
    (p₁ : Pf Γ (tr w p ρ (rename (three 4 2 0) Power.claim)) (60*T))
    (p₂ : Pf Γ (tr w p ρ (rename (three 5 4 0) Power.claim)) (60*T))
    (p₃ : Pf Γ (tr w p ρ (rename (three 6 5 0) Power.claim)) (60*T)) :
    Pf Γ (tr w p ρ (.mem 3 6)) (61*T) := by
  have eq : ForcedUnique.Equalities Γ w p (60*T) := ForcedUnique.equalities A C v (by decide)
  have b : Bundle.Ready Γ w p ρ graphTests (60*T) := by
    refine ⟨⟨fun q m => ?_⟩,v,names⟩
    simp only [graphTests,equality,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact left
    · exact right
    · exact fn
    · exact p₁
    · exact p₂
    · exact p₃
    · exact literalLaw eq.refl
    · exact literalLaw eq.symm
    · exact literalLaw eq.trans
    · exact literalLaw eq.mem
  exact Force.pad (b.force graphBound le_rfl room A.order (by decide)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross.High.Map
end
