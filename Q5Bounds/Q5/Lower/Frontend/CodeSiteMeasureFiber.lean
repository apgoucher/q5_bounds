import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFiberPure
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportFrozen
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedTotal
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFiberGuard
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureThreeSend
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionPair
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueFinish

/-! # Graph fibers at the seed

Separate the fiber at one condition and keep its original name. The
map test puts the graph, the index, and the fiber in the fifth power.
Their three images transfer the one direction of the equation needed
at the seed and contradict the denial of any suitable fiber.
-/
set_option pp.maxSteps 1300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Measure.Pinned (targetSite)
open Force (Pf T Site tr named edge pad carry comp carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt carryEq carryActive)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {S W M L H p q r s a g x y b u j J : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] Force.tr memAt eqAt
open Measure.Seed (fiberEquation fiberReceipt traceIndex hit fiber)
open Superhuge (subset mapOn notF)
open GraphKit (depth)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

open Measure (Pr ap move take specialize)
open Measure.Seed.Support (Env)
open Q5Bounds.Frontend.SetProof.Order (closed)
variable {i l D z i' g' b' : Fin n}
namespace Fiber

open Measure.Seed.Support.Pick (args argsMap)
open Force (Bundle)
open private closedAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestReflect
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
variable {w : Site n}

def four (b a g i : Fin n) : Fin 4 → Fin n := Fin.cases b (three a g i)

theorem fourMap (f : Fin n → Fin m) (b a g i : Fin n) :
    f ∘ four b a g i = four (f b) (f a) (f g) (f i) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))

theorem equationAt {k : Nat} (w : Site n) (p : Fin n) (σ : Fin k → Fin n) (b a g i : Fin k) :
    tr w p σ (fiberEquation b a g i) =
      tr w p (four (σ b) (σ a) (σ g) (σ i)) (fiberEquation 0 1 2 3) := by
  change tr w p σ (rename (four b a g i) (fiberEquation 0 1 2 3)) = _
  rw [Force.trRename,fourMap]

theorem selected (v : Pf Γ (Force.valid w q) 512)
    (frozen : Pf Γ (Select.frozen w b (args a g i a) test) 0) :
    Pf Γ (tr w q (four b a g i) (fiberEquation 0 1 2 3)) T := by
  have h := Select.frozenAt (small.trans (by decide)) frozen (Force.sameContext Γ) v
  rw [show fiberEquation (0 : Fin 4) 1 2 3 =
    rename (Fin.cases 0 (args 1 2 3 1)) (.all (Select.iffAt test)) from rfl,
    Force.trRename,show four b a g i ∘ Fin.cases 0 (args 1 2 3 1) =
      Fin.cases b (args a g i a) from funext
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))]
  exact pad h (by decide)

private def source : List (HF.Formula 6) :=
  [closed 6 Order.eqRefl,closed 6 Order.eqSymm,closed 6 Order.eqTrans,closed 6 Order.eqMem,
   fiberEquation 0 1 2 3,subset 1 4,mapOn 2 1 5]

private theorem srcSmall : ∀ q ∈ source, depth q ≤ 2^220 := by
  simp only [source,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private theorem srcRule : Pr source (rule 0 2 3) 780 := by
  have E : Env source :=
    ⟨List.get_mem source (0 : Fin 7),List.get_mem source (1 : Fin 7),
     List.get_mem source (2 : Fin 7),List.get_mem source (3 : Fin 7)⟩
  exact makeRule (a:=1) (l:=5) E (take (List.get_mem source (6 : Fin 7)))
    (take (List.get_mem source (4 : Fin 7)))

private theorem srcSub : Pr source (subset 0 4) 120 :=
  subDomain (a:=1) (g:=2) (i:=3) (take (List.get_mem source (4 : Fin 7)))
    (take (List.get_mem source (5 : Fin 7)))

theorem input (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (nb : Pf Γ (named (targetSite α) b) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (ng : Pf Γ (named (targetSite α) g) 512) (ni : Pf Γ (named (targetSite α) i) 512)
    (eq : Pf Γ (tr (targetSite α) q (four b a g i) (fiberEquation 0 1 2 3)) T)
    (sub : Pf Γ (tr (targetSite α) q (two a (ρ 4)) (subset 0 1)) (2*T+2000))
    (fn : Pf Γ (tr (targetSite α) q (three g a (ρ 2)) (mapOn 0 1 2)) (2*T+2000)) :
    Pf Γ (tr (targetSite α) q (two b (ρ 4)) (subset 0 1)) (3*T) ∧
    Pf Γ (tr (targetSite α) q (three b g i) (rule 0 1 2)) (4*T) := by
  have A := Listing.basis c.frame.head.origin
  have v := pad vq (show 512 ≤ T by decide)
  let σ : Fin 6 → Fin n := Fin.cases b (Fin.cases a (Fin.cases g (three i (ρ 4) (ρ 2))))
  have env : Bundle.Ready Γ (targetSite α) q σ source (2*T+2000) := by
    refine ⟨⟨fun p hp => ?_⟩,v,?_⟩
    · simp only [source,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact pad (closedAt (ForcedUnique.refl A v)) (by decide)
      · exact pad (closedAt (ForcedUnique.symm A q)) (by decide)
      · exact pad (closedAt (ForcedUnique.trans A q)) (by decide)
      · exact pad (closedAt (ForcedUnique.mem A q)) (by decide)
      · rw [equationAt]
        exact pad eq (by decide)
      · rw [show subset (1 : Fin 6) 4 = rename (two 1 4) (subset 0 1) from rfl,
          Force.trRename,SetArithmetic.two_map]
        exact sub
      · rw [show mapOn (2 : Fin 6) 1 5 = rename (three 2 1 5) (mapOn 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact fn
    · exact Fin.cases (pad nb (by decide)) (Fin.cases (pad na (by decide))
        (Fin.cases (pad ng (by decide)) (Fin.cases (pad ni (by decide))
          (Fin.cases (c.frame.ready.names 4) (fun _ => c.frame.ready.names 2)))))
  have bd := env.force srcSub le_rfl srcSmall A.order (by decide)
  have law := env.force srcRule le_rfl srcSmall A.order (by decide)
  rw [show subset (0 : Fin 6) 4 = rename (two 0 4) (subset 0 1) from rfl,
    Force.trRename,SetArithmetic.two_map] at bd
  rw [show rule (0 : Fin 6) 2 3 = rename (three 0 2 3) (rule 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at law
  exact ⟨pad bd (by decide),pad law (by decide)⟩

theorem indexFifth (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (ni : Pf Γ (named (targetSite α) i) 512)
    (il : Pf Γ (memAt (targetSite α) q i (ρ 2)) (2*T+2000)) :
    Pf Γ (memAt (targetSite α) q i (t 5)) (56*T) := by
  have r := Force.allE (u:=HF.Formula.imp (.mem 0 1) (.mem 0 (2 : Fin 3)))
    (by decide) c.frame.head.firstSubsetLast ni
  let σ : Fin 3 → Fin n := Fin.cases i (two (t 0) (t 5))
  rw [← c.frame.slot] at il
  have z : Pf Γ (tr (targetSite α) q σ (.mem 0 1)) (4*T) := by
    rw [Listing.atomicAt]
    exact pad il (by decide)
  have o := Force.mp (a:=.mem 0 1) (b:=.mem 0 2) (by decide) r
    (pad vq (by decide)) (pad qp (by decide)) z
  rw [Listing.atomicAt] at o
  exact pad o (by decide)

open Collection.Cross (Run ReadyRooms Down downImp upEntry downMem)

theorem downRule : Down (rule (0 : Fin 3) 1 2) (40*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (Collection.Cross.downAll (downImp (upEntry (r:=4) 2 0 3)
    (downMem 0 1) (by decide)) (by decide) s pt ns yes) (by decide)

-- Three image slots follow b,i,g,a,J,s.
private def facts : List (HF.Formula 9) :=
  [closed 9 Order.eqRefl,closed 9 Order.eqSymm,closed 9 Order.eqTrans,closed 9 Order.eqMem,
   functional 4,entry 4 0 6,entry 4 2 7,entry 4 1 8,rule 6 7 8,fiberEquation 0 3 2 1]

private theorem smallFacts : ∀ p ∈ facts, depth p ≤ 2^220 := by
  simp only [facts,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private theorem pure : Pr facts (fiberReceipt 4 5 3 2 1 0) 700 := by
  have E : Env facts :=
    ⟨List.get_mem facts (0 : Fin 10),List.get_mem facts (1 : Fin 10),
     List.get_mem facts (2 : Fin 10),List.get_mem facts (3 : Fin 10)⟩
  exact receipt (b':=6) (g':=7) (i':=8) E (take (List.get_mem facts (4 : Fin 10)))
    (take (List.get_mem facts (5 : Fin 10))) (take (List.get_mem facts (6 : Fin 10)))
    (take (List.get_mem facts (7 : Fin 10))) (take (List.get_mem facts (8 : Fin 10)))
    (take (List.get_mem facts (9 : Fin 10)))

def slots (ρ : Fin 7 → Fin n) (a g i : Fin n) : Fin 10 → Fin n :=
  Fin.cases i (Fin.cases g (Fin.cases a ρ))

theorem slotsMap (f : Fin n → Fin m) (ρ : Fin 7 → Fin n) (a g i : Fin n) :
    f ∘ slots ρ a g i = slots (f ∘ ρ) (f a) (f g) (f i) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

private theorem slotRule (w : Site n) (q : Fin n) (ρ : Fin 7 → Fin n)
    (a g i b b' g' i' : Fin n) :
    tr w q (Fin.cases b (slots ρ a g i)) output =
    tr w q (Fin.cases b (Fin.cases i (Fin.cases g (Fin.cases a (Fin.cases (ρ 5)
      (Fin.cases (ρ 6) (three b' g' i'))))))) (fiberReceipt 4 5 3 2 1 0) := by
  let k : Fin 6 → Fin 11 := Fin.cases 0 (Fin.cases 1 (Fin.cases 2 (three 3 9 10)))
  let l : Fin 6 → Fin 9 := Fin.cases 0 (Fin.cases 1 (Fin.cases 2 (three 3 4 5)))
  rw [show output = rename k (fiberReceipt 4 5 3 2 1 0) from rfl,
    show fiberReceipt (4 : Fin 9) 5 3 2 1 0 = rename l (fiberReceipt 4 5 3 2 1 0) from rfl,
    Force.trRename,Force.trRename]
  congr 1
  funext j
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl fun _ => rfl)))) j

theorem read (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (vs : Pf Γ (Force.valid (targetSite α) s) 512)
    (pin : Pf Γ (edge (targetSite α) s (α 13)) (4*T))
    (nb : Pf Γ (named (targetSite α) b) 512) (na : Pf Γ (named (targetSite α) a) 512)
    (ng : Pf Γ (named (targetSite α) g) 512) (ni : Pf Γ (named (targetSite α) i) 512)
    (left : RowAt Γ α S (ρ 5) s b x b') (middle : RowAt Γ α S (ρ 5) s g y g')
    (right : RowAt Γ α S (ρ 5) s i z i')
    (eq : Pf Γ (tr (targetSite α) s (four b a g i) (fiberEquation 0 1 2 3)) (4*T))
    (law : Pf Γ (tr (targetSite α) s (three b' g' i') (rule 0 1 2)) (270*T)) :
    Pf Γ (tr (targetSite α) s (Fin.cases b (slots ρ a g i)) output) (316*T) := by
  have A := Listing.basis c.frame.head.origin
  have v := pad vs (show 512 ≤ T by decide)
  have E := ForcedUnique.equalities (h:=315*T) A c.frame.head.un.closure v (by decide)
  let σ : Fin 9 → Fin n := Fin.cases b (Fin.cases i (Fin.cases g (Fin.cases a
    (Fin.cases (ρ 5) (Fin.cases (ρ 6) (three b' g' i'))))))
  have env : Bundle.Ready Γ (targetSite α) s σ facts (315*T) := by
    refine ⟨⟨fun p hp => ?_⟩,v,?_⟩
    · simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact closedAt E.refl
      · exact closedAt E.symm
      · exact closedAt E.trans
      · exact closedAt E.mem
      · rw [show functional (4 : Fin 9) = rename (fun _ => 4) (functional (0 : Fin 1))
          from rfl,Force.trRename]
        let P := edge (targetSite α) s (α 13)
        have h := Force.down (A.map (Force.addContext Γ P)).order (by decide +kernel)
          (Order.extra P c.frame.ready.live) (Order.extra P v) (Force.get List.mem_cons_self)
          (Order.extra P c.graph.fn)
        exact pad (h.inlineProof pin) (by decide +kernel)
      · rw [show entry (4 : Fin 9) 0 6 = rename (three 4 0 6) (entry 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact pad left.row (by decide)
      · rw [show entry (4 : Fin 9) 2 7 = rename (three 4 2 7) (entry 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact pad middle.row (by decide)
      · rw [show entry (4 : Fin 9) 1 8 = rename (three 4 1 8) (entry 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact pad right.row (by decide)
      · rw [show rule (6 : Fin 9) 7 8 = rename (three 6 7 8) (rule 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact pad law (by decide)
      · rw [equationAt]
        exact pad eq (by decide)
    · exact Fin.cases (pad nb (by decide)) (Fin.cases (pad ni (by decide))
        (Fin.cases (pad ng (by decide)) (Fin.cases (pad na (by decide))
          (Fin.cases (c.frame.ready.names 5) (Fin.cases (c.frame.ready.names 6)
            (Fin.cases left.image (Fin.cases middle.image fun _ => right.image)))))))
  rw [slotRule _ _ _ _ _ _ _ b' g' i']
  exact pad (env.force pure le_rfl smallFacts A.order (by decide)) (by decide)

open private Measure.Seed.Support.Pick.argsLive
  from Q5Bounds.Q5.Lower.Frontend.ForcingMeasureChosen
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro

private theorem below (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (paid : Collection.Payment (Funded.inputs ps))
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (ng : Pf Γ (named (targetSite α) g) 512) (ni : Pf Γ (named (targetSite α) i) 512)
    (nb : Pf Γ (named (targetSite α) b) 512)
    (frozen : Pf Γ (Select.frozen (targetSite α) b (args a g i a) test) 0)
    (sub : Pf Γ (tr (targetSite α) q (two a (ρ 4)) (subset 0 1)) (2*T+2000))
    (fn : Pf Γ (tr (targetSite α) q (three g a (ρ 2)) (mapOn 0 1 2)) (2*T+2000))
    (il : Pf Γ (memAt (targetSite α) q i (ρ 2)) (2*T+2000))
    (no : Pf Γ (tr (targetSite α) q (slots ρ a g i) refusal) (2*T+2000)) :
    Pf Γ .bot (318*T) := by
  have eq := selected vq frozen
  obtain ⟨bd,law⟩ := input c vq nb na ng ni eq sub fn
  have mb := c.frame.subsetFifth vq qp nb bd
  have mg := c.frame.mapFifth vq qp na ng (pad sub (by decide)) (pad fn (by decide))
  have mi := indexFifth c vq qp ni il
  refine pad (c.withThree (d:=317*T) vq qp nb ng ni (pad mb (by decide))
    (pad mg (by decide)) mi ?_) (by decide)
  intro m Δ f e s x y z b' g' i' vs sq left middle right
  let h := c.map e
  have A := Listing.basis h.frame.head.origin
  have v := pad vs (show 512 ≤ T by decide)
  have w := pad (carryValid e vq) (show 512 ≤ T by decide)
  have pin := Foundation.chain A h.frame.ready.live w v sq (carryEdge e qp)
  have law' := carryTr e law
  rw [SetArithmetic.three_map] at law'
  have moved := Force.down A.order (by decide +kernel) w v sq law'
  have sent := h.sendThree run rooms paid vs (pad pin (by decide)) (carry e nb) (carry e ng)
    (carry e ni) left middle right (by decide +kernel) downRule (by decide)
    (pad moved (by decide +kernel))
  have eq' := carryTr e eq
  rw [fourMap] at eq'
  have test' := Force.down A.order (by decide +kernel) w v sq eq'
  have yes := read h vs (pad pin (by decide)) (carry e nb) (carry e na) (carry e ng) (carry e ni)
    left middle right (pad test' (by decide +kernel)) sent
  have n := carryTr e no
  rw [slotsMap] at n
  have badAt := Force.allE (u:=notF output) (by decide +kernel) n (carry e nb)
  have fail := Force.mp (a:=output) (b:=.bot) (e:=316*T) (by decide +kernel)
    badAt (pad vs (by decide)) (pad sq (by decide)) yes
  rw [Union.botAt] at fail
  exact pad fail (by decide)

private theorem atArgs (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (fee : test ∈ ps) (run : Run) (rooms : ReadyRooms (Funded.inputs ps))
    (paid : Collection.Payment (Funded.inputs ps))
    (na : Pf Γ (named (targetSite α) a) 512)
    (ng : Pf Γ (named (targetSite α) g) 512) (ni : Pf Γ (named (targetSite α) i) 512) :
    Pf Γ (tr (targetSite α) (α 13) (slots ρ a g i) claim) (320*T) := by
  have laws : Force.Laws Γ (targetSite α) := (Listing.basis c.frame.head.origin).order
  have live : ∀ k, Pf Γ (named (targetSite α) (slots ρ a g i k)) T :=
    Fin.cases (pad ni (by decide)) (Fin.cases (pad ng (by decide))
      (Fin.cases (pad na (by decide)) c.frame.ready.names))
  refine fromDenialAt laws c.frame.ready.live live ?_
  refine pad (Decide.belowI (a:=bad) (b:=.bot) (d:=318*T+100) (by decide +kernel) ?_) (by decide)
  intro m Δ f e q vq qp badAt
  rw [Union.botAt]
  have names : ∀ k, Pf Δ (named ((targetSite α).map f) ((f ∘ slots ρ a g i) k)) T :=
    fun k => carry e (live k)
  obtain ⟨sub,fn,il,no⟩ := parts (laws.map e) (pad vq (by decide)) names badAt
  let h := c.map e
  refine pad (h.withFrozen (d:=318*T) fee small (args (f a) (f g) (f i) (f a))
    (Measure.Seed.Support.Pick.argsLive (carry e na) (carry e ng) (carry e ni) (carry e na)) ?_)
    (by decide)
  intro l Ξ k j' b nb frozen
  let ej := comp e j'
  have sub' := carryTr j' sub
  have fn' := carryTr j' fn
  rw [SetArithmetic.two_map] at sub'
  rw [SetArithmetic.three_map] at fn'
  rw [argsMap] at frozen
  rw [slotsMap] at no
  have no' := carryTr j' no
  rw [slotsMap] at no'
  exact below (c.map ej) run rooms paid (carryValid j' vq) (carryEdge j' qp)
    (carry ej na) (carry ej ng) (carry ej ni) nb frozen sub' fn' (Foundation.carryMem j' il) no'

theorem required (fee : test ∈ ps) (run : Run) (rooms : ReadyRooms (Funded.inputs ps))
    (paid : Collection.Payment (Funded.inputs ps)) : Required ps (fiber 4 5 6 2) := by
  intro n Γ α W M L H t ρ j S u c
  change Pf Γ (tr _ _ ρ (.all (.all (.all claim)))) _
  refine pad (Decide.forallI (d:=320*T+12) (by decide +kernel) ?_) (by decide)
  intro m Δ f e a na
  refine Decide.forallI (d:=320*T+6) (by decide +kernel) ?_
  intro l Ξ k j' g ng
  refine Decide.forallI (d:=320*T) (by decide +kernel) ?_
  intro r Ψ w h i ni
  let all := comp e (comp j' h)
  rw [show w ∘ Fin.cases g (k ∘ Fin.cases a (f ∘ ρ)) =
    Fin.cases (w g) (Fin.cases (w (k a)) (w ∘ k ∘ f ∘ ρ)) from
    funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))]
  exact atArgs (a:=w (k a)) (g:=w g) (i:=i) (c.map all) fee run rooms paid
    (carry (comp j' h) na) (carry h ng) ni

end Fiber
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
