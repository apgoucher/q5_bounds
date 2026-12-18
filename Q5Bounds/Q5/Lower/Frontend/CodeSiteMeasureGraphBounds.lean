import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphBoundsBase

/-! Fix a level for the graph on the fifth power name.
Pay the comparison of the two name domains once before opening any row. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T K named get pad comp carry)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Order.Compose (Hit done)
open Atoms.Equation (openOne)
open Greatest.Permutation.Diagonal (components down)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {S U V Y W M L H B k p q x y z δ : Fin n} {t : Fin 6 → Fin n}
  {ps : List (HF.Formula 5)} {Q : HF.Formula n}
open private Decide.Graph.activatePair from Q5Bounds.Q5.Lower.Frontend.CodeCheckRealiseTag
open Measure.Pinned (Registry downward)
variable {e : Fin n}

namespace Bounds

private theorem cross (reg : Registry Γ e) (dw : Pf Γ (downward e) 512)
    (im : Pf Γ (entry e U Y) 512) (l : Pf Γ (.mem x U) 512)
    (sz : depth Q ≤ 256)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v, Pf Δ (entry (f e) (f x) v) 512 → Pf Δ (.mem v (f Y)) 640 →
        Pf Δ (rename f Q) d) : Pf Γ Q (max 520 d + 48) := by
  refine openOne (Measure.Pinned.Signed.belowImage dw im l) (of_decide_eq_true rfl) sz ?_
  intro Δ i h
  have v : Pf Δ (entry e.succ x.succ 0) 512 := pad h (by decide)
  exact go i 0 v (pad ((reg.map i).member (u:=U.succ) v (carry i im) (carry i l)) (by decide))

private theorem imageLow (reg : Registry Γ e) (dw : Pf Γ (downward e) 512)
    (fr : Decide.CheckRank.Frame Γ δ V) (im : Pf Γ (entry e U Y) 512)
    (low : Pf Γ (.mem Y V) (2^102)) (h : Pf Γ (Child U x) 512)
    (xy : Pf Γ (entry e x y) 512) : Pf Γ (.mem y V) T := by
  refine pad (openChild (d:=2^110) h (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i r c l _ o
  refine pad (Greatest.Permutation.byParts (Q:=.mem (f y) (f V)) (e:=2^109) o
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Θ g j a b p
  have k := comp i j
  have eq := (fr.map k).ground.equality
  have left := eq.leftMem p.both
  have right := eq.rightMem p.outer
  refine pad (cross (Q:=.mem (g (f y)) (g (f V))) (d:=2^108)
    (reg.map k) (carry k dw) (carry k im) (pad (carry j l) (by decide))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m'' Ξ u w r' rr' rY
  have s := comp k w
  have mid := down (fr.map s) (carry s low) rY
  refine pad (cross (Q:=.mem (u (g (f y))) (u (g (f V)))) (d:=2^107)
    (reg.map s) (carry s dw) rr' (pad (carry w right) (by decide))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m₁ Λ v j' b' bb' br
  have endLow := down ((fr.map s).map j') (carry j' mid) br
  have endMem := (reg.map (comp s j')).member (carry (comp s j') xy) bb'
    (pad (carry (comp w j') left) (by decide))
  exact pad (down ((fr.map s).map j') endLow endMem) (by decide)

private theorem childOld (a : Collection.Domain Γ α W M L S)
    (low : Inside Γ (targetSite α) L U 0) (h : Pf Γ (Child U x) 512) :
    Inside Γ (targetSite α) L x (2^122) := by
  constructor
  · refine pad (openChild (d:=2^121) h (of_decide_eq_true rfl) ?_) (by decide)
    intro m Δ f i r c l _ p
    have fr := a.data.low.map i
    exact pad (components fr (down fr (carry i low.low) l) p).1 (by decide)
  · refine pad (openChild (d:=2^121) h (of_decide_eq_true rfl) ?_) (by decide)
    intro m Δ f i r c l z p
    have t := Decide.Graph.activatePair (targetSite (f ∘ α)) c z p l
    exact ((low.map i).child (a.data.map i) (p:=c) (y:=f x) (pad t (by decide))).live

theorem build (a : Collection.Domain Γ α W M L S)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (ns : Pf Γ (entry (α 5) S (α 16)) 0)
    (im : Pf Γ (entry (α 5) U Y) 0) (old : Inside Γ (targetSite α) L U 0)
    (fr : Decide.CheckRank.Frame Γ δ V) (lt : Pf Γ (.mem δ (α 11)) 24)
    (l : Pf Γ (.mem U V) (2^102)) (r : Pf Γ (.mem Y V) (2^102)) :
    Bounds Γ α S U δ V := by
  refine ⟨fr,lt,?_⟩
  intro m Δ f i x h
  have g := comp e i
  have reg := (Measure.Pinned.registryAt _).map g
  have u := childOld (a.map i) (old.map i) h
  have mem := (a.map i).old u
  refine ⟨pad mem (by decide),⟨?_,pad u.live (by decide)⟩,?_⟩
  · refine pad (openChild (d:=2^110) h (of_decide_eq_true rfl) ?_) (by decide)
    intro k Ξ v j t c w _ o
    have b := fr.map (comp i j)
    exact pad (components b (down b (carry (comp i j) l) w) o).1 (by decide)
  · intro y j
    have dw : Pf Δ (downward (f (α 5))) 512 := pad (carry g (Measure.Pinned.downwardAt _)) (by decide)
    have l := imageLow (U:=f U) (Y:=f Y) reg dw (fr.map i) (pad (carry i im) (by decide)) (carry i r) h j
    have v := reg.member (u:=f S) (v:=f (α 16)) (pad j (by decide : 512 ≤ 2^125)) (pad (carry i ns) (by decide))
      (pad mem (by decide))
    exact ⟨l,pad v (by decide)⟩

end Bounds
open CodeInduction.ForcedFinish
open private Prepared.Bearing.matrixDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.size Order.Given.left
  Order.Given.right Order.Given.split from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
open private Symmetry.Image.pairIn from Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryCodes

namespace Bounds

private theorem lastLimit (e : Force.extend α (expanded (target (site Ω))) Γ) :
    Pf Γ (Head.limitAt (α 11)) 512 := by
  have t := carry e (Prepared.Bearing.HeadSite.full _)
  rw [Line.rename_comp] at t
  have m := Order.Given.mk t ((GraphKit.depth_rename _ Prepared.Bearing.matrix).le.trans
    (Prepared.Bearing.matrixDepth.trans (by decide)))
  have s := Order.Given.left (Order.Given.split m)
  have s₁ := Order.Given.right (Order.Given.split s)
  have s₂ := Order.Given.right (Order.Given.split s₁)
  have s₃ := Order.Given.right (Order.Given.split s₂)
  have s₄ := Order.Given.right (Order.Given.split s₃)
  have a := Order.Given.right (Order.Given.split s₄)
  rw [GraphKit.Premise.atIndex,Line.rename_comp] at a
  have w := Order.Given.split (Order.Given.right (Order.Given.split a))
  have lim := Order.Given.left (Order.Given.split (Order.Given.left w))
  exact pad (Order.Given.pf lim) (by decide)

private theorem containPair (a : Decide.CheckRank.Frame Γ δ M)
    (lim : Pf Γ (Head.limitAt δ) 512) (small : Pf Γ (.mem z M) (2^223))
    (p : Pf Γ (VonNeumannArithmetic.ordered U Y z) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ γ V, Decide.CheckRank.Frame Δ γ V → Pf Δ (.mem γ (f δ)) 24 →
      Pf Δ (.mem (f U) V) (2^102) → Pf Δ (.mem (f Y) V) (2^102) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^223)+2^111) := by
  let P := Head.limitAt δ
  let Q := HF.Formula.mem z M
  have i := Force.addContext Γ P
  have j := Force.addContext (P::Γ) Q
  have k := comp i j
  have result : Pf (Q :: P :: Γ) .bot (d+2^110) := by
    refine Union.chooseRegular (x:=z) (d:=d) (a.map k)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) ?_
    intro m Δ f a γ V fr h l
    have e := comp k a
    obtain ⟨u,y⟩ := components fr l (carry e p)
    exact go e γ V fr h (pad u (by decide)) (pad y (by decide))
  have b : Pf (P::Γ) .bot (max d (2^223)+2^110+3) :=
    ((Order.extra P small).cut result).enlarge (of_decide_eq_true rfl) (by omega)
  exact pad (b.inlineProof lim) (by omega)

theorem withStage (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Collection.Domain Γ α W M L S)
    (l : Pf Γ (named (targetSite α) U) 512) (r : Pf Γ (named (targetSite α) Y) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ γ V, Decide.CheckRank.Frame Δ γ V → Pf Δ (.mem γ (f (α 11))) 24 →
      Pf Δ (.mem (f U) V) (2^102) → Pf Δ (.mem (f Y) V) (2^102) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^223)+2^112) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  refine pad (openOne (q:=.bot) (e:=max d (2^223)+2^111+100) (Decide.NumberCases.obtainZero k.nums.seed)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ i z
  refine pad (openOne (q:=.bot) (e:=max d (2^223)+2^111) (Order.makePairs (k.map i).pair U.succ Y.succ)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Ψ j o
  have t := comp i j
  have b := (a.map t).data
  have low := Symmetry.Image.pairIn (x:=U.succ.succ) (y:=Y.succ.succ) (z:=1) (j:=0)
    b.high (k.map t).pair (carry j z)
    (pad (carry t (Live.toHigh a.data l)) (by decide))
    (pad (carry t (Live.toHigh a.data r)) (by decide)) (pad o (by decide))
  exact containPair (d:=d) (U:=U.succ.succ) (Y:=Y.succ.succ) (z:=0)
    b.high (lastLimit (comp e t)) low o (fun v => go (comp t v))

end Bounds
open private shorten from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionHead

private theorem atGraph (a : Collection.Domain Γ α W M L S)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (ns : Pf Γ (entry (α 5) S (α 16)) 0) (l : Inside Γ (targetSite α) L U 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ δ V, Bounds Δ (f ∘ α) (f S) (f U) δ V → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^223)+2^119) := by
  have low := a.old l
  have down : Pf Γ (Measure.Pinned.downward (α 5)) (2^116) :=
    pad (carry e (Measure.Pinned.downwardAt _)) (by decide)
  have yes := Measure.Pinned.Signed.belowImage (x:=U) (H:=S) (H':=α 16)
    down (pad ns (by decide)) (pad low (by decide))
  refine pad (openOne (q:=.bot) (e:=max d (2^223)+2^112+2^118) yes (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ i im
  have g := comp e i
  have reg := (Measure.Pinned.registryAt _).map g
  let P := named (targetSite (Fin.succ ∘ α)) 0
  have ny : Pf Δ P (max 560 (2^116)+74) :=
    reg.member (h:=2^116) (x:=U.succ) (u:=S.succ) (y:=0) (v:=(α 16).succ)
      (pad im (by decide)) (pad (carry i ns) (by decide)) (pad (carry i low) (by decide))
  have j := Force.addContext Δ P
  have z := comp i j
  have r : Pf (P::Δ) .bot (max d (2^223)+2^112) := by
    refine Bounds.withStage (U:=U.succ) (Y:=0) (d:=d) (comp e z) (a.map z)
      (pad (carry z l.live) (by decide)) (get List.mem_cons_self) ?_
    intro m Θ f t δ V h r u v
    have k := comp z t
    exact go k δ V (Bounds.build (Y:=f 0) (U:=f U.succ) (a.map k) (comp e k) (carry k ns)
      (carry (comp j t) im) (l.map k) h r u v)
  exact pad (r.inlineProof ny) (by omega)

theorem withBounds (h : Head ps Γ α W M L H t B k) (a : Collection.Domain Γ α W M L S)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ δ V, Bounds Δ (f ∘ α) (f S) (f (t 5)) δ V → Pf Δ .bot d) :
    Pf Γ .bot (max d (100*T)+2^210) := by
  have ns := Measure.Pinned.namesImage h.origin (x:=S) (pad a.namesAt (by decide))
  let P := entry (α 5) S (α 16)
  have i := Force.addContext Γ P
  have out : Pf (P::Γ) .bot (max d (100*T)+2^121) := by
    refine pad (shorten (d:=max d (2^223)+2^119) (α:=α) (x:=t 5) ((h.chain.inside 5).map i) ?_)
      (by unfold T; omega)
    intro Δ j l
    have z := comp i j
    exact atGraph (U:=t 5) (d:=d) (a.map z) (comp h.origin z) (carry j (get (u:=P) List.mem_cons_self)) l
      (fun u => go (comp z u))
  apply (ns.cut out).enlarge
  · exact of_decide_eq_true rfl
  · unfold T
    omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
