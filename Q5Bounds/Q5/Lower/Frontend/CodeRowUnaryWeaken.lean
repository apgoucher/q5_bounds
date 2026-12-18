import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryGeneralize
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignRelation

/-! # Applying a shifted free assignment to strengthening

The old formula uses one extra *free* variable. A stack extension
would provide a bound variable. Instead the old free assignment
must agree with the new one at the successor of each relevant index.
Here N is the arity of the old formula from the premise header.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth)
open Strong (Pf ap get extra pad carry fit)
open MP (sat satMap satDepth)
open MP.Witness (into fork)
open Recognize (site)
open Row.Rejection (decoderGround liveAssignment)
open HistoryAgreement.Graph (Ground)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

variable {n : Nat} {Γ : List (HF.Formula n)} {U D V b y x τ : Fin n}

theorem read (E : Order.EqEnv Γ) (idV : Pf Γ (.eq V U) 145)
    (a : Pf Γ (every U D V b) 0) (u : Pf Γ (.mem τ U) 24) :
    Pf Γ (sat U D b τ) 512 := by
  have h := Order.AtRank.mem (by decide) E
    (Order.AtRank.refl (by decide) E τ) (Order.AtRank.symm (by decide) E idV)
  have s : price (every U D V b) ≤ Strong.K := by
    apply fit
    simp only [every,depth,satDepth]
    decide
  have g := (a.allE τ).enlarge (max_le le_rfl s) le_rfl
  rw [rename,rename,satMap] at g
  exact pad (ap g (ap h u)) (by decide)

open Alignment (oldFree freeMap matchSize)
open GraphKit (depth_and depth_ex)
variable {N T : Fin n}

def shiftedFree (U T N x : Fin n) :=
  ex (andF (.mem 0 U.succ) (oldFree T.succ 0 x.succ N.succ))

theorem shiftedFreeSize (U T N x : Fin n) : depth (shiftedFree U T N x) ≤ 860 := by
  have m := matchSize U.succ T.succ N.succ N.succ 0 x.succ
  simp only [Alignment.matchAt,shiftedFree,depth_and,depth_ex,depth] at m ⊢
  omega

def Shift (Γ : List (HF.Formula n)) (U T D N b y x : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ τ, Pf Δ (.mem (f x) (f U)) 8192 →
    Pf Δ (.mem τ (f U)) 24 → Pf Δ (oldFree (f T) τ (f x) (f N)) 24 →
    Pf Δ (sat (f U) (f D) (f b) τ) 512 →
    Pf Δ (sat (f U) (f D) (f y) (f x)) (2^241)

theorem fromShift (G : Ground Γ U) (idV : Pf Γ (.eq V U) 145)
    (live : Pf Γ (.mem x U) 8192) (a : Pf Γ (every U D V b) 0)
    (ass : Pf Γ (shiftedFree U T N x) (2^241))
    (s : Shift Γ U T D N b y x) : Pf Γ (sat U D y x) (2^242) := by
  let H := andF (.mem 0 U.succ) (oldFree T.succ 0 x.succ N.succ)
  have e := Strong.bind Γ H
  have old := carry e a
  rw [everyMap] at old
  have small : depth (ex H) ≤ 860 := shiftedFreeSize U T N x
  have h : Pf (H :: Γ.map (rename Fin.succ)) H 0 := get List.mem_cons_self
  have c : price H ≤ Strong.K := fit (by rw [depth_ex] at small;omega)
  have w := h.left c
  have r := read (G.site.eq.map e) (carry e idV) old w
  refine pad (ass.exE (e:=2^241) (q:=sat U D y x) ?_ (Strong.room (small.trans (by decide)))
    (Strong.room (by rw [satDepth];decide))) (by decide)
  rw [satMap]
  exact s e 0 (carry e live) w (h.right c) r

abbrev loc : Fin 17 → Fin 21 := shifted id
abbrev hypotheses := atAll loc 0 :: opened (initial 1) 4

def UnderTest : Prop :=
  ∀ Δ, Force.extend id hypotheses Δ →
    Rejection.Probe.Tester MatrixEval.RejectPath.Unary.bad Δ loc →
    Shift Δ (loc (site 2)) (loc (site 4)) (loc (site 3)) 1 0 (loc 10) (loc 9)

theorem toRow : Force.extend loc Rejection.seeded hypotheses := by
  have u : Force.extend id Rejection.seeded (initial 1) := by
    intro p hp
    rw [renameId]
    rcases List.mem_cons.mp hp with rfl|i
    · exact List.mem_cons_self
    exact .tail _ (.tail _ (Rejection.keepTable _ i))
  have e := Force.comp (Force.comp u (into (initial 1) 4))
    (into (fork (initial 1) 4) 1)
  have a := Force.comp e (Force.addContext (opened (initial 1) 4) (atAll loc 0))
  exact a

private theorem same : Pf Rejection.seeded (.eq 8 (site 2)) 145 := by
  have g := Recognize.into (Row.opened (Rejection.rowOf Rejection.lookupLaws)) 7 Recognize.fields
  exact extra _ (Recognize.carry g (Row.header (Rejection.rowOf Rejection.lookupLaws)).1)

theorem UnderTest.read (s : UnderTest)
    (ass : Pf hypotheses (shiftedFree (loc (site 2)) (loc (site 4)) 1 (loc 9)) (2^241)) :
    FromAll (opened (initial 1) 4) (shifted id) 0 := by
  have old : Pf hypotheses (every (loc (site 2)) (loc (site 3)) (loc 8) 0) 0 := by
    have h : Pf hypotheses (atAll loc 0) 0 := get List.mem_cons_self
    rw [atAll,Children.answer,MP.satAt] at h
    exact h
  unfold FromAll
  rw [conclusion,Children.answer,MP.satAt]
  refine pad (Rejection.Probe.TestLaw.withUnary (d:=2^242)
    (q:=sat (loc (site 2)) (loc (site 3)) (loc 10) (loc 9)) toRow
    (by rw [satDepth]; decide) ?_) (by decide)
  intro Δ e test
  have i := Force.comp toRow e
  have a := carry e ass
  have h := carry e old
  rw [renameId] at a h
  exact fromShift (decoderGround.map i) (carry i same) (carry i liveAssignment)
    h a (s Δ e test)

end Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
end
