import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflVariable
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFree

/-! # From successful table rows to substitution at a live extended stack

The depth-zero term row is first applied to the original stack on both
sides. This proves uniqueness of the substituend's value, including for
a code whose length is nonstandard in the internal natural numbers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open MatrixEval.RejectPath
variable {ps : List (HF.Formula 5)}

/-- A variable referring to the head gives the actual head value. -/
def Head : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {U T v t s a z : Fin n},
    Base Γ → Ground Γ U → Order.closed n adjoinF ∈ Γ →
    Pf Γ (rename (two U T) Line.termsF) 8192 → Pf Γ (.mem s U) 8192 →
    Pf Γ (.mem v U) 0 → Pf Γ (ordered v t s) 0 → Pf Γ (number a) 512 →
    Pf Γ (tagged 0 a z) 0 → Pf Γ (empty z) 0 →
    Pf Γ (tripleF T a s v) (2^231+2^230)

def rowCost := transferCost - 2^220

def CertifiedRows (ps : List (HF.Formula 5)) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ ps → Tester Inst.bad Γ f →
    ∀ {k : Nat} {x a b z : Fin n}, Query Γ f 0 x x x → Query Γ f k x a b →
    Pf Γ (number x) 512 → Pf Γ (number a) 512 → Pf Γ (number b) 512 →
    Pf Γ (number z) 0 → Pf Γ (empty z) 0 →
    Pf Γ (row (k == 1) (k == 1) (f (site 2)) (f (site 4)) (f (site 3)) x z a b) rowCost

theorem rootSame (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem t U) 8192) (zero : Pf Γ (empty z) 0)
    (h : Pf Γ (row false false U T D x z x x) rowCost) :
    Pf Γ (same T t t x x) (rowCost+10) := by
  have q := freeSelf A G terms live
  have w : Pf Γ (hole false T t t z x) 2 :=
    (get (Γ:=.bot :: Γ) (p:=.bot) (d:=0) List.mem_cons_self).impI.enlarge
      (of_decide_eq_true rfl) le_rfl
  have r := zeroAlign zero live live q w
  exact pad (rowUse h r) (by decide)

theorem headValue (rule : Head) (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem s U) 8192)
    (head : Pf Γ (.mem v U) 0) (stack : Pf Γ (ordered v t s) 24)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a z) 0)
    (zero : Pf Γ (empty z) 0) (pu : Pf Γ (tripleF T a s u) 0) :
    Pf Γ (.eq u v) (2^232) := by
  let P := ordered v t s
  have e := Force.addContext Γ P
  have top := rule (t:=t) (A.map e) (G.map e) (DecoderArithmetic.Values.closedMap e paid)
    (extra P terms) (extra P live) (extra P head) (get List.mem_cons_self)
    (pad (extra P na) (by decide)) (extra P tag) (extra P zero)
  let Q := tripleF T a s v
  have j := Force.addContext Γ Q
  have k := Term.variableUnique (x:=v) (y:=u) (A.map j) (G.map j) (extra Q terms) (extra Q live)
    (pad (extra Q na) (by decide)) (extra Q tag) (by decide)
    (extra Q pu) (get List.mem_cons_self)
  have h := Recognize.close (p:=Q) (by unfold Q; rw [GuardRewrite.Lookup.tripleDepth];decide) (of_decide_eq_true rfl) k
  exact pad (ap h (top.inlineProof stack)) (by decide)

theorem rootHole (rule : Head) (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem s U) 8192)
    (head : Pf Γ (.mem v U) 0) (stack : Pf Γ (ordered v t s) 24)
    (zero : Pf Γ (empty z) 0)
    (val : Pf Γ (tripleF T x t v) 0) (unique : Pf Γ (same T t t x x) (rowCost+10)) :
    Pf Γ (hole true T s t z x) (rowCost+48) := by
  apply holeIntro (d:=rowCost+40)
  intro m Δ g e a na tag
  apply sameIntro (d:=rowCost+28)
  intro k Θ j ext l r pl pr
  have i := Force.comp e ext
  have tr := carry i terms
  rw [Line.rename_comp,SetArithmetic.two_map] at tr
  have c := carry i stack
  rw [Order.renameOrdered] at c
  have u := headValue rule (A.map i) (G.map i) (DecoderArithmetic.Values.closedMap i paid)
    tr (carry i live) (carry i head) c (MP.numMap ext na)
    (MP.Tag.mapTag ext tag) (carry i zero) pl
  have w := carry i unique
  rw [sameMap] at w
  have h := carry i val
  rw [tripleMap] at h
  have q := sameUse w h pr
  exact pad (Order.AtRank.trans (by decide) (A.map i).eq u q) (by decide)

theorem rootAlignment (rule : Head) (tail : Vac.FreeTail) (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (l : Pf Γ (.mem s U) 8192) (r : Pf Γ (.mem t U) 8192)
    (head : Pf Γ (.mem v U) 0) (stack : Pf Γ (ordered v t s) 24)
    (zero : Pf Γ (empty z) 0)
    (val : Pf Γ (tripleF T x t v) 0) (h : Pf Γ (row false false U T D x z x x) rowCost) :
    Pf Γ (aligned true U T x z s t) (rowCost+8448) := by
  have p := rootSame A G terms r zero h
  have b := rootHole rule A G paid terms l head stack zero val p
  have u : Pf Γ (free T s t) (2^231+74) := by
    refine freeBy A G terms l r ?_
    intro m Δ g e i a ni tag
    have c := carry e stack
    rw [Order.renameOrdered] at c
    intro k Θ j ext w
    exact tail (A.map e) (G.map e) c (DecoderArithmetic.Values.closedMap e paid) ni tag ext w
  exact pad (zeroAlign zero l r u b) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
