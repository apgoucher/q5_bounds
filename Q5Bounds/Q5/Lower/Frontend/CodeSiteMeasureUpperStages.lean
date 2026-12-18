import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureUpper

/-! # Two successive regular stages below a

The fourth head in the retained graph gives cofinality and limit.
The allocator agrees with the original order on the three forcing slots.
It takes the simultaneous decision deduction as a separate input. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth)
open Order.Compose (done bounded trans ordOfReg)
open Force (Pf T named get pad carry comp carryValid carryEdge)
open Decide
open CodeInduction.ForcedFinish
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Power.Recode (Uniform good)
namespace Upper

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U W L M u z β θ H γ J : Fin n}

open private Prepared.Bearing.matrixDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.size Order.Given.left
  Order.Given.right Order.Given.split from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
open private Power.Recode.carryBound from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerStages
open Power.Recode (withHead withUpper carryGood)

/-- Project the fourth head, keeping its original ordinal in slot 9. -/
theorem head (e : Force.extend α (expanded (target (site Ω))) Γ) :
    Pf Γ (Head.limitAt (α 9)) 256 ∧ Pf Γ (Head.cofinal (α 9)) 256 := by
  have t := carry e (Prepared.Bearing.HeadSite.full _)
  rw [Line.rename_comp] at t
  have m := Order.Given.mk t ((GraphKit.depth_rename _ Prepared.Bearing.matrix).le.trans
    (Prepared.Bearing.matrixDepth.trans (by decide)))
  have s := Order.Given.left (Order.Given.split m)
  have s' := Order.Given.right (Order.Given.split s)
  have s'' := Order.Given.right (Order.Given.split s')
  have s''' := Order.Given.right (Order.Given.split s'')
  have a := Order.Given.left (Order.Given.split s''')
  rw [GraphKit.Premise.atIndex,Line.rename_comp] at a
  have w := Order.Given.split (Order.Given.right (Order.Given.split a))
  have lim := Order.Given.left (Order.Given.split (Order.Given.left w))
  exact ⟨pad (Order.Given.pf lim) (by decide),pad (Order.Given.pf (Order.Given.right w)) (by decide)⟩

/-- Only the simultaneous decision proof is required of the upper stages. -/
def AtHead (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W L M}, Universe Γ (index α L) U W M → ∀ {u β θ H},
    Union.Stage Γ (index α L) u θ H → Pf Γ (.mem β θ) 24 →
    Pf Γ (bounded u β) 24 → Pf Γ (good θ) 48 →
    Uniform Γ (targetSite α) u H

private theorem stage (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ (index α L) U W M)
    (O : Order.Frame Γ (α 11) (α 14) (α 15))
    (low : CheckRank.Frame Γ θ H) (sm : Pf Γ (.mem θ (α 9)) 24)
    (mem : Pf Γ (.mem u H) 512) (live : Pf Γ (named (targetSite α) u) 512)
    (body : ∀ {Δ}, Force.extend id Γ Δ → Union.Stage Δ (index α L) u θ H → Pf Δ .bot d) :
    Pf Γ .bot (d+78) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have hi := trans (ordOfReg un.data.high.reg) un.data.rise sm
  let R := HF.Formula.mem θ (α 11)
  have i := Force.addContext Γ R
  have r := comp e i
  have t := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) r)
  have st : Union.Stage (R :: Γ) (index α L) u θ H := ⟨low.map i,Order.extra R sm,
    get List.mem_cons_self,Order.extra R mem,Order.extra R live,O.map i,t.pair,
    DecoderArithmetic.Values.closedMap i (Union.projectionLaw e),NumberCases.obtainZero t.nums.seed⟩
  exact pad ((body i st).inlineProof hi) (by omega)

attribute [local irreducible] Power.Recode.good Order.Compose.bounded

private theorem stages (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ (index α L) U W M)
    (O : Order.Frame Γ (α 11) (α 14) (α 15))
    (lim : Pf Γ (Head.limitAt (α 9)) 0)
    (co : Pf Γ (Head.cofinal (α 9)) 48)
    (mem : Pf Γ (.mem u L) 24)
    (live : Pf Γ (named (targetSite α) u) 512)
    (run : AtHead Ω)
    (paid : closedAtInput Power.Recode.rule.sentence ∈ Ω)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ γ J, Union.Stage Δ (index (f ∘ α) (f L)) (f u) γ J →
      Power.Local Δ (targetSite (f ∘ α)) (f u) J → Pf Δ .bot d) :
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
      have b := Power.Recode.carryBound j l.opened.right.pf
      refine withUpper (d:=d+156) (un.data.low.map ij) lim' lt k b ?_
      intro o Ξ g h γ J G sm hj rise
      have r := comp ij h
      refine stage (d:=d+78) (comp e r) (move un r) (O.map r) (F.map h) (carry h lt)
        (carry h hu) (carry r live) ?_
      intro A a first
      have ra := comp r a
      refine stage (d:=d) (comp e ra) (move un ra) (O.map ra) (G.map a)
        (carry a sm) (carry a hj) (carry ra live) ?_
      intro B b' second
      have ab := comp a b'
      have r' := comp r ab
      have h' := comp h ab
      have st := stageMap first b'
      have ex' := comp e r'
      have data := move un r'
      have lift := carry h' k
      have liftb := Power.Recode.carryBound h' b
      have liftg := carryGood h' gh
      have uniform : Uniform B (targetSite ((g ∘ f ∘ Fin.succ) ∘ α)) (g (f u.succ)) (g H) :=
        run ex' data st lift liftb liftg
      have c := carry ab rise
      exact body r' _ _ second (recode ex' data paid st second c uniform))
  exact pad (l.elim (p:=.bot) (done sel) (of_decide_eq_true rfl)) (by omega)

set_option maxHeartbeats 350000 in
/-- Iterate this rule without adding the cost of the previous name to the
height of the callback. The same name z gets the rank, filter and row laws. -/
theorem allocate (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ (index α L) U W M)
    (paid : closedAtInput Power.rule.sentence ∈ Ω)
    (sheet : closedAtInput Power.Recode.rule.sentence ∈ Ω)
    (run : AtHead Ω) (low : Inside Γ (targetSite α) L u (2^243))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ J z, Inside Δ (targetSite (f ∘ α)) (f L) z (2^243) →
      Power.Filtered Δ (targetSite (f ∘ α)) (f u) J z →
      Power.Rows Δ (targetSite (f ∘ α)) (f u) z → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^243)+2^121) := by
  refine pad (Union.withOrder (d:=max d (2^243)+2^120+2048) e un.data.low.ground.equality ?_)
    (by omega)
  intro Δ i _ O
  let P := HF.Formula.mem u L
  let Q := named (targetSite α) u
  let R := Head.cofinal (α 9)
  let S := Head.limitAt (α 9)
  let Ξ := S :: R :: Q :: P :: Δ
  have j : Force.extend id Δ Ξ :=
    Atoms.EqLogic.keep fun _ g => .tail _ (.tail _ (.tail _ (.tail _ g)))
  have ij : Force.extend id Γ Ξ := comp i j
  have lim : Pf Ξ S 0 := get List.mem_cons_self
  have co : Pf Ξ R 48 := get (.tail _ List.mem_cons_self)
  have m : Pf Ξ P 24 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have l : Pf Ξ Q 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have e' := comp e ij
  have un' := move un ij
  have b := stages (α:=α) (u:=u) (d:=d+96) e' un' (O.map j) lim co m l run sheet
    (by
      intro k Λ f h γ J st loc
      have r := comp ij h
      refine emit (comp e r) (move un r) paid st loc ?_
      intro p Υ g g' z
      exact go (comp r g') (g J) z)
  have atHead := head (comp e i)
  have lim' : Pf Δ S 256 := atHead.1
  have co' : Pf Δ R 256 := atHead.2
  have a := (b.inlineProof (Order.extra R (Order.extra Q (Order.extra P lim')))).inlineProof
    (Order.extra Q (Order.extra P co'))
  have live : Pf Δ Q (2^243) := carry i low.live
  have mem : Pf Δ P (2^243) := carry i low.low
  apply (mem.cut ((Order.extra P live).cut a)).enlarge
  · simp only [Q,P,Force.named,price,depth,Force.K]
    omega
  omega

open private Prepared.Bearing.anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing
open Prepared.Bearing (anchor)
open Prepared.Bearing.HeadSite (graphSlots)
open Order.Compose.Joint.Ordinals (regulars headClosed)
open GraphKit.Orders (regularF)

/-- At the fourth index, both ω and λ lie strictly below a. -/
private theorem positions {j : Fin 8 → Fin n} (a : Pf Γ (rename j anchor) 0)
    (low : Pf Γ (.mem W (j 1)) 24) :
    Pf Γ (regularF (j 4)) 512 ∧ Pf Γ (.mem (j 4) (j 6)) 566 ∧
    Pf Γ (.mem W (j 4)) 700 ∧ Pf Γ (.mem (j 3) (j 4)) 300 := by
  obtain ⟨reg,_,rise⟩ := regulars a
  have ord := Prepared.Bearing.HeadSite.PinBuild.ordinal reg
  have h := Order.Given.mk a
    ((GraphKit.depth_rename j anchor).le.trans (Prepared.Bearing.anchorDepth.trans (by decide)))
  have g := Order.Given.left (Order.Given.split h)
  have tail := Order.Given.right (Order.Given.split g)
  have c := Order.Given.left (Order.Given.split tail)
  have c₂ := Order.Given.right (Order.Given.split c)
  have c₃ := Order.Given.right (Order.Given.split c₂)
  have l : Pf Γ (.mem (j 3) (j 4)) 300 :=
    pad (Order.Given.pf (Order.Given.left (Order.Given.split c₃))) (by decide)
  have mid : Pf Γ (.mem (j 2) (j 3)) 300 :=
    pad (Order.Given.pf (Order.Given.left (Order.Given.split c₂))) (by decide)
  have bot : Pf Γ (.mem (j 1) (j 2)) 300 :=
    pad (Order.Given.pf (Order.Given.left (Order.Given.split c))) (by decide)
  exact ⟨reg,rise,pad (trans ord (trans ord (trans ord l mid) bot) low) (by decide),l⟩

private theorem listing (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M)
    (reg : Pf Γ (regularF (α 9)) 24)
    (rise : Pf Γ (.mem (α 9) (α 11)) 24)
    (small : Pf Γ (.mem W (α 9)) 24)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ L H, Universe Δ (index (f ∘ α) L) H (f W) (f M) → Pf Δ .bot d) :
    Pf Γ .bot (d+2^142+4096) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have fr := un.data.high.below rise
  have t := fr.existsLevel
  have i := Union.opening t
  have reg' := carry i reg
  rw [Order.Compose.renReg] at reg'
  have low : CheckRank.Frame _ (α 9).succ 0 :=
    ⟨fr.ground.map i,reg',pad t.opened.pf (by decide)⟩
  have ext := comp e i
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) ext)
  have u := un.data.map i
  have h : FamilySite.Data _ ((targetSite α).map Fin.succ) W.succ (α 9).succ 0 (α 11).succ M.succ :=
    ⟨low,u.high,carry i small,carry i rise,u.nums,u.carrier,u.names⟩
  have res := Listing.choose (q:=.bot) (d:=d) h k (setupSeparation Λ)
    ((headClosed (setupTheory Λ)).map ext) (of_decide_eq_true rfl) (by
      intro m Δ f j H law live
      exact go (comp i j) (f 0) H ⟨h.map j,live,law⟩)
  exact pad (t.elim (p:=.bot) (done res) (of_decide_eq_true rfl)) (by omega)

theorem withListing (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ L H, Universe Δ (index (f ∘ α) L) H (f W) (f M) →
        Pf Δ (.mem (f (α 8)) (f (α 9))) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+2^143) := by
  have a := carry e (Prepared.Bearing.HeadSite.asAnchor (Prepared.Bearing.HeadSite.full _))
  rw [Line.rename_comp] at a
  let P := rename (α ∘ graphSlots) anchor
  let Q := regularF (α 9)
  let R := HF.Formula.mem (α 9) (α 11)
  let S := HF.Formula.mem W (α 9)
  let A := HF.Formula.mem (α 8) (α 9)
  let Ξ := A :: S :: R :: Q :: P :: Γ
  have i : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))
  have h : Pf (P :: Γ) P 0 := get List.mem_cons_self
  obtain ⟨reg,rise,small,lt⟩ := positions (j:=α ∘ graphSlots) h (Order.extra P un.data.small)
  have j := comp e i
  have t := un.map i
  have l : Pf Ξ A 0 := get List.mem_cons_self
  have r := listing (d:=d) (α:=α) j t (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self)) (by
      intro m Δ f k L H v
      exact go (comp i k) L H v (carry k l))
  have b := r.inlineProof (Order.extra S (Order.extra R (Order.extra Q lt)))
  have c := b.inlineProof (Order.extra R (Order.extra Q small))
  exact pad (((c.inlineProof (Order.extra Q rise)).inlineProof reg).inlineProof a) (by omega)

end Upper
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
