import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasurePairBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairLaw
import Q5Bounds.Q5.Lower.Frontend.CodeSitePureLift
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRules

/-! # Interpreting the ordered pair of two names

The doubleton test quantifies over all live names. Its proof specializes
the membership equivalence at a fresh argument without a region guard.
The outer doubleton has both inner names active, so closure supplies
their liveness. The three doubleton equations give the ordered pair by
ordinary existential introduction under the forcing translation.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.PairName
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T K get pad comp carry named tr)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin n → Fin m} {α : Fin 19 → Fin n} {w : Force.Site n}
  {B W M δ V p x y z c u v a b : Fin n}
local notation "op" => VonNeumannArithmetic.ordered
open private PairRows.point from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairLaw
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open Force (Bundle carryValid)

/-! The regular level V may be higher than the lower listing. The two
tags and their ordered pair belong to V. The requested doubleton is a
component of that ordered pair, so it too belongs to V. Raise its
membership to the final level and certify liveness from the two rows. -/
open private PairRows.withTags PairRows.below
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairName
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Order.Compose (Hit Goal done)

private theorem renDouble (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (doubleton x y z) = doubleton (f x) (f y) (f z) := rfl

private theorem renEmpty (f : Fin n → Fin m) (x : Fin n) :
    rename f (empty x) = empty (f x) := rfl

private theorem ofRows (rows : PairRows Γ x y z) : Goal Γ (dbl x y z) 156 := by
  obtain ⟨c,a,b,vac,pa,pb,row⟩ := rows
  unfold dbl
  refine Goal.witness c ?_
  rw [Line.rename_ex, Line.rename_ex]
  refine Goal.witness a ?_
  rw [Line.rename_ex]
  refine Goal.witness b ?_
  simp only [Line.rename_and,renEmpty,Decide.Graph.orderedEq,renDouble]
  exact (done vac).leftRight ((done pa).leftRight ((done pb).leftRight (done row)))

private theorem ofThree (l : PairRows Γ x x u) (r : PairRows Γ x y v)
    (s : PairRows Γ u v z) : Pf Γ (pair x y z) 228 := by
  have a : Goal Γ (pair x y z) 228 := by
    unfold pair
    refine Goal.witness u ?_
    rw [Line.rename_ex]
    refine Goal.witness v ?_
    simp only [Line.rename_and,renDbl]
    exact (ofRows l).leftRight ((ofRows r).leftRight (ofRows s))
  exact a ((pairDepth ..).trans (by decide))

private theorem shorten (h : Inside Γ w V x T)
    (go : ∀ {Δ}, Force.extend id Γ Δ → Inside Δ w V x 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d T+6) := by
  let P := HF.Formula.mem x V
  let Q := named w x
  have i : Force.extend id Γ (Q::P::Γ) :=
    Atoms.EqLogic.keep fun _ m => .tail _ (.tail _ m)
  have b := go i ⟨get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩
  apply (h.low.cut ((Order.extra P h.live).cut b)).enlarge
  · simp only [price,K,Force.named,depth]
    omega
  omega

private theorem certify (un : Universe Γ α B W M) (k : Decide.Family.Laws Γ)
    (F : Decide.CheckRank.Frame Γ δ V) (sm : Pf Γ (.mem δ (α 11)) 24)
    (lx : Inside Γ (targetSite α) V x 0) (ly : Inside Γ (targetSite α) V y 0)
    (h : PairRows Γ x y z) (lo : Pf Γ (.mem z V) (2^224)) :
    Inside Γ (targetSite α) V z T := by
  let P := HF.Formula.mem z V
  have i := Force.addContext Γ P
  have a := (un.map i).data
  have u := Decide.CheckRank.memberIn (y:=z) (e:=0) (F.map i) a.high (carry i sm)
    (get List.mem_cons_self)
  have rows : Live.Rows (P::Γ) (targetSite α) z :=
    (h.map i).rows (k.map i).nums.eq (carry i lx.live) (carry i ly.live)
  have n := Live.ofRows a (k.map i).pair (k.map i).unions rows (pad u (by decide))
  exact ⟨pad lo (by decide),pad (n.inlineProof lo) (by decide)⟩

private theorem withDouble (un : Universe Γ α B W M) (k : Decide.Family.Laws Γ)
    (F : Decide.CheckRank.Frame Γ δ V) (sm : Pf Γ (.mem δ (α 11)) 24)
    (lx : Inside Γ (targetSite α) V x T) (ly : Inside Γ (targetSite α) V y T)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Inside Δ (targetSite (f ∘ α)) (f V) z T →
      PairRows Δ (f x) (f y) z → Pf Δ .bot d) : Pf Γ .bot (max d T+1200) := by
  refine pad (shorten (d:=max d T+1160) lx ?_) (by omega)
  intro Δ i x₀
  refine pad (shorten (d:=d+1150) (ly.map i) ?_) (by omega)
  intro Θ j y₀
  have ij := comp i j
  refine pad (PairRows.withTags (d:=d+96) (k.map ij) x y ?_) (by omega)
  intro m Ξ f r c a b t vac left right outer
  refine Greatest.Permutation.byParts (Q:=.bot) (e:=d) outer (of_decide_eq_true rfl) ?_
  intro l Λ g s u z part
  have ext := comp r s
  have e := comp ij ext
  have a₀ := x₀.map (comp j ext)
  have b₀ := y₀.map ext
  have rows : PairRows Λ (g (f x)) (g (f y)) z :=
    ⟨g c,g a,g b,carry s vac,carry s left,carry s right,part.both⟩
  have bound := PairRows.below (c:=g c) (F.map e) (k.map e) (carry s vac)
    (pad a₀.low (by decide)) (pad b₀.low (by decide)) (carry s left) (carry s right)
    (carry s outer) part
  exact go e z (certify (un.map e) (k.map e) (F.map e) (carry e sm) a₀ b₀ rows bound) rows

theorem withName (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α B W M) (F : Decide.CheckRank.Frame Γ δ V)
    (sm : Pf Γ (.mem δ (α 11)) 24)
    (lx : Inside Γ (targetSite α) V x T) (ly : Inside Γ (targetSite α) V y T)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Inside Δ (targetSite (f ∘ α)) (f V) z T →
      Pf Δ (pair (f x) (f y) z) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (20*T)+2^180) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  refine pad (withDouble (d:=max d T+2800) un k F sm lx lx ?_) (by omega)
  intro m Δ f i u nu left
  refine pad (withDouble (d:=max d T+1500) (un.map i) (k.map i) (F.map i)
    (carry i sm) (lx.map i) (ly.map i) ?_) (by omega)
  intro l Θ g j v nv right
  have ij := comp i j
  refine pad (withDouble (d:=228+d) (un.map ij) (k.map ij) (F.map ij)
    (carry ij sm) (nu.map j) nv ?_) (by omega)
  intro o A h r z nz outer
  have rr := ofThree (left.map (comp j r)) (right.map r) outer
  have step := Force.addContext A (pair (h (g (f x))) (h (g (f y))) z)
  have out := go (comp (comp ij r) step) z (nz.map step) (get List.mem_cons_self)
  exact out.inlineProof rr

private theorem openHit {P : HF.Formula (n+1)} {h : Nat} (p : Hit Γ (ex P) h)
    (go : ∀ {Δ}, Force.extend Fin.succ Γ Δ → Hit Δ P 0 → Pf Δ .bot d) :
    Pf Γ .bot (max h d + 48) :=
  p.elim (p:=.bot) (e:=d) (done (go (Order.added P Γ) p.opened)) (of_decide_eq_true rfl)

private theorem dblDepth (x y z : Fin n) : depth (dbl x y z) ≤ 430 := by
  change depth (rename (three x y z) (dbl 0 1 2)) ≤ 430
  rw [GraphKit.depth_rename]
  decide +kernel

private theorem readDbl (r : Pf Γ (dbl x y z) 48)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      PairRows Δ (f x) (f y) (f z) → Pf Δ .bot d) : Pf Γ .bot (d+400) := by
  have start := Hit.mk r (dblDepth ..)
  refine pad (openHit (d:=d+330) start ?_) (by omega)
  intro Δ i t
  refine pad (openHit (d:=d+275) t ?_) (by omega)
  intro Θ j u
  refine pad (openHit (d:=d+216) u ?_) (by omega)
  intro Ξ k h
  let P := empty (2 : Fin (n+3))
  let Q := op x.succ.succ.succ 2 1
  let R := op y.succ.succ.succ 2 0
  let S := doubleton 1 0 z.succ.succ.succ
  have e : Force.extend id Ξ (S::R::Q::P::Ξ) :=
    Atoms.EqLogic.keep fun _ m => .tail _ (.tail _ (.tail _ (.tail _ m)))
  have ans := go (comp (comp i j) (comp k e)) ⟨2,1,0,
    get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),
    get (.tail _ (.tail _ List.mem_cons_self)), get (.tail _ List.mem_cons_self),
    get List.mem_cons_self⟩
  have hl := h.left.pf
  have q := h.right.left.pf
  have a := h.right.right.left.pf
  have b := h.right.right.right.pf
  exact pad ((((ans.inlineProof (Order.extra R (Order.extra Q (Order.extra P b)))).inlineProof
    (Order.extra Q (Order.extra P a))).inlineProof (Order.extra P q)).inlineProof hl) (by omega)

private theorem readPair (pr : Pf Γ (pair x y z) T)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ u v, PairRows Δ (f x) (f x) u → PairRows Δ (f x) (f y) v →
      PairRows Δ u v (f z) → Pf Δ .bot d) : Pf Γ .bot (max d T + 1300) := by
  have start := Hit.mk pr ((pairDepth ..).trans (by decide))
  refine pad (openHit (d:=d+1248) start ?_) (by omega)
  intro Δ i t
  refine pad (openHit (d:=d+1200) t ?_) (by omega)
  intro Θ j h
  have a := h.left.pf
  have c := h.right.left.pf
  have r := h.right.right.pf
  refine readDbl (d:=d+800) (x:=x.succ.succ) (y:=x.succ.succ) (z:=1) (pad a (by decide)) ?_
  intro m Ξ f k left
  have q := carry k c
  rw [renDbl] at q
  refine readDbl (d:=d+400) q ?_
  intro l Λ g w right
  have u := comp k w
  have s := carry u r
  rw [renDbl] at s
  refine readDbl (d:=d) s ?_
  intro o A e b outer
  exact go (comp (comp i j) (comp u b)) (e (g (f 1))) (e (g (f 0)))
    (left.map (comp w b)) (right.map b) outer

open Measure (Pr take)
attribute [local irreducible] Force.tr

/-- The pointwise argument of the rank pairing proof is valid for
every live argument, including a name outside the original listing. -/
theorem unguarded (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (r : PairRows Γ x y z) :
    Pf Γ (tr w p (three x y z) (doubleton 0 1 2)) (9*T) := by
  unfold doubleton
  refine pad (Decide.forallI (d:=2^247+9110) (by decide) ?_) (by decide)
  intro m Δ f i a _
  have D := A.map i
  have v := carryValid i vp
  have left := Force.ap (D.here.refl (f p) (f x)) v
  have right := Force.ap (D.here.refl (f p) (f y)) v
  let σ : Fin 5 → Fin m := Fin.cases a (Fin.cases (f z) (three (f y) (f x) (f x)))
  have h := PairRows.point D (E.map i) σ (r.map i) v
    (pad left (by decide)) (pad right (by decide))
  unfold tr at h ⊢
  exact h

private def equations : List (HF.Formula 5) :=
  [doubleton 2 2 1, doubleton 2 3 0, doubleton 1 0 4]

private theorem assemble : Pr equations (op 2 3 4) 72 := by
  have l : Pr equations (doubleton 2 2 1) 0 := take List.mem_cons_self
  have r : Pr equations (doubleton 2 3 0) 0 := take (.tail _ List.mem_cons_self)
  have k : Pr equations (doubleton 1 0 4) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have h : Pr equations (ex (andF (doubleton 3 3 2)
      (andF (doubleton 3 4 0) (doubleton 2 0 5)))) 60 :=
    Deriv.exI 0 (l.andI (r.andI k (by decide +kernel)) (by decide +kernel)) (by decide +kernel)
  exact Deriv.exI 1 h (by decide +kernel)

private theorem sizes : ∀ u ∈ equations, depth u ≤ 2^220 := by
  simp only [equations,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private theorem atThree (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512)
    (nx : Pf Γ (named w x) T) (ny : Pf Γ (named w y) T)
    (nz : Pf Γ (named w z) T) (nu : Pf Γ (named w u) T) (nv : Pf Γ (named w v) T)
    (left : PairRows Γ x x u) (right : PairRows Γ x y v) (outer : PairRows Γ u v z) :
    Pf Γ (tr w p (three x y z) (op 0 1 2)) (10*T) := by
  let σ : Fin 5 → Fin n := Fin.cases v (Fin.cases u (three x y z))
  have r : Bundle.Ready Γ w p σ equations (9*T) := by
    refine ⟨⟨fun q h => ?_⟩,pad vp (by decide),Fin.cases nv (Fin.cases nu
      (Fin.cases nx (Fin.cases ny (fun _ => nz))))⟩
    simp only [equations,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · rw [show doubleton (2 : Fin 5) 2 1 =
        rename (three 2 2 1) (doubleton 0 1 2) from rfl,Force.trRename,SetArithmetic.three_map]
      exact unguarded A E vp left
    · rw [show doubleton (2 : Fin 5) 3 0 =
        rename (three 2 3 0) (doubleton 0 1 2) from rfl,Force.trRename,SetArithmetic.three_map]
      exact unguarded A E vp right
    · rw [show doubleton (1 : Fin 5) 0 4 =
        rename (three 1 0 4) (doubleton 0 1 2) from rfl,Force.trRename,SetArithmetic.three_map]
      exact unguarded A E vp outer
  have t := r.force assemble le_rfl sizes A.order (by decide)
  rw [show op (2 : Fin 5) 3 4 = rename (three 2 3 4) (op 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at t
  exact pad t (by decide)

private theorem deny (A : Foundation.Data Γ w) (E : Order.EqEnv Γ) (C : Decide.NameClosure Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (nx : Pf Γ (named w x) T) (ny : Pf Γ (named w y) T) (nz : Pf Γ (named w z) 512)
    (left : PairRows Γ x x u) (right : PairRows Γ x y v) (outer : PairRows Γ u v z)
    (no : Pf Γ ((tr w p (three x y z) (op 0 1 2)).imp .bot) 0) :
    Pf Γ .bot (11*T) := by
  have same : Force.extend id Γ Γ := Atoms.EqLogic.keep fun _ h => h
  obtain ⟨l,r⟩ := outer.both E w p
  have lu := C same p z u vp nz l
  have lv := C same p z v vp nz r
  let P := named w u
  let Q := named w v
  have i : Force.extend id Γ (Q::P::Γ) :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have yes := atThree (A.map i) (E.map i) (carryValid i vp) (carry i nx) (carry i ny)
    (pad (carry i nz) (by decide)) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (left.map i) (right.map i) (outer.map i)
  have bad := Force.ap (Order.extra Q (Order.extra P no)) yes
  apply (lu.cut ((Order.extra P lv).cut bad)).enlarge _ (by decide)
  simp only [price,K,Force.named,depth]
  omega

theorem force (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α B W M) (vp : Pf Γ (Force.valid (targetSite α) p) T)
    (nx : Pf Γ (named (targetSite α) x) T) (ny : Pf Γ (named (targetSite α) y) T)
    (nz : Pf Γ (named (targetSite α) z) T) (pr : Pf Γ (pair x y z) T) :
    Pf Γ (tr (targetSite α) p (three x y z) (op 0 1 2)) (15*T) := by
  let Q := tr (targetSite α) p (three x y z) (op 0 1 2)
  let P := Q.imp .bot
  let N := named (targetSite α) z
  let V := Force.valid (targetSite α) p
  let Δ := V::N::P::Γ
  have i : Force.extend id Γ Δ :=
    Atoms.EqLogic.keep fun _ m => .tail _ (.tail _ (.tail _ m))
  have no : Pf Δ P 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have live : Pf Δ N 512 := get (.tail _ List.mem_cons_self)
  have valid : Pf Δ V 512 := get List.mem_cons_self
  have bad : Pf Δ .bot (max (11*T) T+1300) := by
    refine readPair (d:=11*T) (x:=x) (y:=y) (z:=z) (Order.extra V
      (Order.extra N (Order.extra P pr))) ?_
    intro m Θ f j u v left right outer
    have k := comp i j
    have g := un.map k
    have neg := carry j no
    unfold P Q at neg
    rw [rename,tr,Line.Ground.renameTranslate,SetArithmetic.three_map] at neg
    exact deny (Listing.basis (comp e k)) g.data.low.ground.equality g.closure
      (carryValid j valid) (carry k nx) (carry k ny) (carry j live) left right outer
      (by unfold tr; exact neg)
  have out := (bad.inlineProof (Order.extra N (Order.extra P vp))).inlineProof (Order.extra P nz)
  apply out.impI.classical.enlarge _ (by decide)
  have bound := lowTr (a:=op 0 1 2) (targetSite α) p (three x y z) (by decide)
  simp only [Q,P,price,K,depth]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.PairName
end
