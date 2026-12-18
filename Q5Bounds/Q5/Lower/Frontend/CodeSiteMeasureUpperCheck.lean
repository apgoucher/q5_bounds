import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureUpperStages
import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLow
import Q5Bounds.Q5.Lower.Frontend.CodeHeadCheck
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyClean

/-! # Live ordinal checks below a regular level

Separate all checks of elements of the ordinal from its level. An
entry of one of these checks is an empty tag of a check of a smaller
ordinal. The same rank theorem therefore puts that child back in the
family. This certifies all the checks together in the final site.
-/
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

open Order.Compose (Hit Goal small)
open Order.Compose.Joint.Ordinals (headClosed)
open CheckSeparation
open Force (checkAt)
open Hierarchy.FirstHead.CheckLow (low lowDepth lowAt)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Family.readTag from Q5Bounds.Q5.Lower.Frontend.CodeFamilyCleanTag
open private Family.openPair from Q5Bounds.Q5.Lower.Frontend.CodeFamilyCleanValue
open private Graph.reasonDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecideChildren
open private NameChild.clean NameChild.family NameChild.carrier NameChild.certified
    NameChild.renFamily NameChild.renCarrier NameChild.atName
  from Q5Bounds.Q5.Lower.Frontend.CodeNameChild

variable {a b x y S t C c g : Fin n} {w : Force.Site n}
attribute [local irreducible] checkAt

private structure Values (Γ : List (HF.Formula n)) (a L S : Fin n) : Prop where
  frame : CheckRank.Frame Γ a L
  rank : Pf Γ (low a L) 0
  filter : Pf Γ (describe .values L a a S) 0

private theorem Values.map (h : Values Γ a L S) (i : Force.extend f Γ Δ) :
    Values Δ (f a) (f L) (f S) := by
  have k := carry i h.rank
  simp only [low,rename,Hierarchy.FirstHead.CheckLow.renClaim] at k
  exact ⟨h.frame.map i,k,carryDescription i h.filter⟩

private theorem Values.bound (h : Values Γ a L S) (sm : Pf Γ (.mem x a) 96)
    (ck : Pf Γ (checkAt y x) 512) : Pf Γ (.mem y L) 513 := by
  have b := (Hit.mk h.rank (small (lowDepth ..))).atSlot x
  rw [Hierarchy.FirstHead.CheckLow.renClaim] at b
  have c := (b.ap sm).atSlot y
  rw [rename,renCheck] at c
  exact (c.ap ck).pf

private theorem Values.put (h : Values Γ a L S) (sm : Pf Γ (.mem x a) 96)
    (ck : Pf Γ (checkAt y x) 512) : Pf Γ (.mem y S) 580 := by
  have c : Goal Γ (childAt y a) 548 := by
    refine Goal.witness x ?_
    rw [Line.rename_and,renCheck]
    exact (done sm).leftRight (done ck)
  exact pad (CheckSeparation.put h.filter (h.bound sm ck)
    (c ((valueDepth ..).le.trans (by decide)))) (by decide)

private theorem tagFromRow (h : Values Γ a L S) (m : Pf Γ (.mem x a) 24)
    (gok : Pf Γ (Graph.good g) 24) (r : Pf Γ (Graph.reason g x t) 550) :
    Pf Γ (tagged S t) 712 := by
  refine Family.openPair (e:=664) (Hit.mk r ((Graph.reasonDepth ..).trans (by decide))) ?_
  intro Δ i b v
  refine Family.openPair (e:=616) v ?_
  intro Θ j entry' tag
  have k := comp i j
  have g' := carry k gok
  rw [Graph.goodMap] at g'
  have a' := h.map k
  have sm := trans (ordOfReg a'.frame.reg) (carry k m) (carry j b.pf)
  have z := a'.put (pad sm (by decide)) (Graph.childCheck g' entry'.pf)
  refine Goal.witness 0 ?_ ((taggedDepth ..).le.trans (by decide))
  rw [Line.rename_and,Graph.tagMap]
  exact (done z).leftRight (done tag.pf)

private theorem taggedOf (h : Values Γ a L S) (m : Pf Γ (.mem z S) 0)
    (inZ : Pf Γ (.mem t z) 24) : Pf Γ (tagged S t) 808 := by
  have q : Hit Γ (childAt z a) 51 :=
    ⟨takeTest h.filter m,(valueDepth ..).le.trans (by decide)⟩
  refine Family.openPair (e:=760) q ?_
  intro Δ i xa chk
  have p := chk
  rw [Graph.checkEq] at p
  refine Family.openPair (e:=712) p ?_
  intro Θ j good row
  have k := comp i j
  have why := Graph.justify (pad good.pf (by decide)) (pad row.pf (by decide))
    (t:=t.succ.succ) (pad (carry k inZ) (by decide))
  exact tagFromRow (h.map k) (carry j xa.pf) good.pf why

private theorem row (h : Values Γ a L S) (m : Pf Γ (.mem z S) 0)
    (u : Pf Γ (entry z y c) 0) (C : Fin n) :
    Pf Γ (Family.entryClauses C S y c) 904 := by
  let P := andF (VonNeumannArithmetic.ordered y.succ c.succ 0) (.mem 0 z.succ)
  have i := Order.added P Γ
  have q := Hit.mk u ((Graph.entDepth ..).trans (by decide))
  have t' := taggedOf (t:=0) (h.map i) (carry i m) q.opened.right.pf
  have t := Hit.mk t' ((taggedDepth ..).le.trans (by decide))
  let Q := andF (HF.Formula.mem 0 S.succ.succ) (Graph.tag 0 (0 : Fin (n+1)).succ)
  have j := Order.added Q (P :: Γ.map (rename Fin.succ))
  have o := carry j q.opened.left.pf
  rw [Graph.orderedEq] at o
  have p := Family.readTag (h.frame.ground.equality.map (comp i j)) C.succ.succ
    (pad t.opened.left.pf (by decide)) t.opened.right.pf o
  have b := t.elim (p:=Family.entryClauses C.succ S.succ y.succ c.succ)
    (e:=720) (done p) (of_decide_eq_true rfl)
  exact q.elim (e:=856) (done b) (of_decide_eq_true rfl)

private theorem clean (h : Values Γ a L S) (C : Fin n) :
    Pf Γ (NameChild.clean C S) 920 := by
  let P := HF.Formula.mem 0 S.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  let Θ := Δ.map (rename Fin.succ)
  let Ξ := entry (2 : Fin (n+3)) 1 0 :: Θ.map (rename Fin.succ)
  have i := Order.added P Γ
  have j : Force.extend Fin.succ Δ Θ := fun _ w => List.mem_map_of_mem w
  have k : Force.extend Fin.succ Θ Ξ := fun _ w => .tail _ (List.mem_map_of_mem w)
  have f := comp i (comp j k)
  have m : Pf Ξ (.mem 2 S.succ.succ.succ) 0 :=
    carry (comp j k) (get (u:=P) List.mem_cons_self)
  have p := row (h.map f) m (y:=1) (c:=0) (get List.mem_cons_self) C.succ.succ.succ
  have goal : Goal Γ (NameChild.clean C S) 920 := (done p).imp.all.all.imp.all
  exact goal (of_decide_eq_true rfl)

private theorem live (data : FamilySite.Data Γ w W a L b M)
    (h : Values Γ a L S) (sm : Pf Γ (.mem x a) 96)
    (ck : Pf Γ (checkAt y x) 512) : Pf Γ (named w y) (2^142) := by
  have rank := CheckRank.memberIn data.low data.high data.rise (h.bound sm ck)
  have l := Order.Compose.inOfMem data.high.lev (pad rank (show _ ≤ 2^140 by decide))
  have dest := (NameChild.atName data.names y).right
  have fam : Goal Γ (NameChild.family y w.carrier) 956 := by
    refine Goal.witness (P:=andF (.mem y.succ 0) (NameChild.clean w.carrier.succ 0)) S ?_
    rw [Line.rename_and]
    exact (done (h.put sm ck)).leftRight (done (clean h _))
  have witness : Goal Γ (NameChild.certified y b) 992 := by
    refine Goal.witness (P:=andF (NameChild.carrier 0 b.succ) (NameChild.family y.succ 0))
      w.carrier ?_
    rw [Line.rename_and,NameChild.renCarrier,NameChild.renFamily]
    exact (done data.carrier).leftRight fam
  have ok := ((done l).leftRight witness) dest.assume.size
  exact pad (Force.ap dest.pf ok) (by decide)

/-- The rank and liveness proofs concern the check returned by withCheck.
The same theorem works for every ordinal strictly below the level. -/
theorem withOrdinal (e : Force.extend α (expanded (target (site Ω))) Γ)
    (data : FamilySite.Data Γ (targetSite α) W a L b M)
    (ck : HeadForcing.checkLaw ∈ Ω)
    (paid : ∀ r ∈ Hierarchy.FirstHead.CheckLow.rules, closedAtInput r.sentence ∈ Ω)
    (lt : Pf Γ (.mem x a) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (checkAt y (f x)) 0 → Inside Δ (targetSite (f ∘ α)) (f L) y (2^243) →
      Pf Δ .bot d) :
    Pf Γ .bot (max d T + 2500) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have reg : GroundRules.Ready Γ Hierarchy.FirstHead.CheckLow.rules :=
    fun r t => BoundedName.receipt e (paid r t) r List.mem_cons_self
  have r := lowAt reg data.low.reg data.low.lev
  let P := low a L
  have i := Force.addContext Γ P
  have closed := (Order.Compose.Joint.Ordinals.headClosed (setupTheory Λ)).map (comp e i)
  have c := (setupSeparation Λ).valuesAt closed L a
  have h : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have v := useFilter (q:=.bot) (e:=max 2 d+48) c (of_decide_eq_true rfl) (by
    intro Δ j t
    have k := comp i j
    have l := carry j h
    simp only [P,low,rename,Hierarchy.FirstHead.CheckLow.renClaim] at l
    have st : Values Δ a.succ L.succ 0 := ⟨(data.low.map k),l,t⟩
    refine HeadForcing.withCheck (Q:=.bot) (HeadForcing.atSite (comp e k) ck)
      x.succ (of_decide_eq_true rfl) ?_
    intro m Θ f b y hyp
    have g := comp k b
    have sm := pad (carry g lt) (show 0 ≤ 96 by decide)
    have chk := pad hyp (show 0 ≤ 512 by decide)
    have lo := (st.map b).bound sm chk
    have ty := live (data.map g) (st.map b) sm chk
    exact go g y hyp ⟨pad lo (by decide),pad ty (by decide)⟩)
  apply (r.cut v).enlarge
  · have sz := lowDepth a L
    simp only [price,depth,Force.K]
    omega
  omega

/-- The starting check for the tower is chosen in the same upper listing
whose data will be used at every power allocation. -/
theorem withLambda (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M)
    (ck : HeadForcing.checkLaw ∈ Ω)
    (paid : ∀ r ∈ Hierarchy.FirstHead.CheckLow.rules, closedAtInput r.sentence ∈ Ω)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ L H y, Universe Δ (index (f ∘ α) L) H (f W) (f M) →
      Pf Δ (checkAt y (f (α 8))) 0 → Inside Δ (targetSite (f ∘ α)) L y (2^243) →
      Pf Δ .bot d) :
    Pf Γ .bot (max d T + 2^144) := by
  refine pad (withListing (d:=max d T+2500) e un ?_) (by omega)
  intro m Δ f i L H high lt
  refine withOrdinal (d:=d) (x:=f (α 8)) (comp e i) high.data ck paid lt ?_
  intro k Ξ g j y ch valid
  exact go (comp i j) (g L) (g H) y (move high j) ch valid

end Upper
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
