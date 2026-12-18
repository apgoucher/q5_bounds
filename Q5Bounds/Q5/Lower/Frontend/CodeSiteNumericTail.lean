import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericSingleHead

/-! # The head of a nonempty numerical assignment

When a bounded quantifier supplies a new witness, the numeric stack has the
form J(w,a) with a previously populated tail a. The singleton table still
uses zero as its program. Only the stack coordinate changes.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Probe.Logic.Special.Counter (join)
open DecoderArithmetic.Values (num closedMap)
variable {W : Fin n}

variable {G : HF.Formula 1} {S : Fin 6 → Fin n} {ν : Fin n}

/-- Validity of the singleton head table for every numerical tail. -/
def BindingLaw (Γ : List (HF.Formula n)) (good : HF.Formula 1) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ z w a y i r t W,
      AddSeed.Pf Δ (number z) 0 → AddSeed.Pf Δ (numeralF z 0) 0 →
      AddSeed.Pf Δ (number w) 0 → AddSeed.Pf Δ (number a) 0 →
      AddSeed.Pf Δ (number y) 0 →
      AddSeed.Pf Δ (pairF w a y) 0 → AddSeed.Pf Δ (number i) 0 →
      Address Δ 0 i z y w z r t → SingleRow Δ W i → Pf Δ (accepts good W) (2^231)

theorem BindingLaw.map (h : BindingLaw Γ good) (e : Force.extend g Γ Δ) :
    BindingLaw Δ good := by
  intro k Θ f j
  exact h (Force.comp e j)

theorem BindingLaw.head (h : BindingLaw Γ good) : HeadLaw Γ good := by
  intro m Δ g e z w y i r t W nz zero nw ny stack ni addr row
  exact pad (h e z w z y i r t W nz zero nw nz ny stack ni addr row) (by decide)

/-- Locate the row whose address uses the new numeric stack. -/
theorem BindingLaw.answer (law : BindingLaw Γ good) (A : Base Γ)
    (paid : Order.closed n adjoinF ∈ Γ) (sg : depth good ≤ 1000)
    (nz : AddSeed.Pf Γ (number z) 0) (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (na : AddSeed.Pf Γ (number a) 0)
    (ny : AddSeed.Pf Γ (number y) 0) (stack : AddSeed.Pf Γ (pairF w a y) 0) :
    Pf Γ (CanHit good 0 z y w) (2^232) := by
  let N := (CanHit good 0 z y w).imp .bot
  let i := Force.addContext Γ N
  have stop : Pf (N::Γ) .bot (2^231+12000) := by
    refine pad (withNumericAddress (d:=2^231+1100) (A.map i) (num i nz) (Index.liftNum i zero)
      (num i nz) (num i ny) (num i nw) ?_) (by decide)
    intro k Θ f j idx r t ni addr
    have v := Force.comp i j
    refine pad (Row.Unary.Lookup.openAdjoin (P:=.bot) (d:=2^231+1000)
      (closedMap v paid) (f z) idx (of_decide_eq_true rfl) ?_) (by decide)
    intro k' Ξ q u W ins
    have post := Force.comp j u
    have full := Force.comp i post
    have zz := Index.liftNum full zero
    have ss := DecoderArithmetic.Values.carry full stack
    rw [Line.rename_pair] at ss
    have zero' := zz
    rw [numeralF] at zero'
    have row : SingleRow Ξ W (q idx) :=
      ⟨q (f z),zero'.enlarge (show AddSeed.K ≤ K by decide) le_rfl,ins⟩
    have ok := law full _ _ _ _ _ _ _ W (num full nz) zz (num full nw)
      (num full na) (num full ny) ss (num u ni) (addr.map u) row
    have answer := row.answer (A.map full) sg (num u ni) ok
    have hit := hitAtAddress sg (by decide) (addr.map u) answer
    have deny := carry post (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N at deny
    rw [rename,canHitMap] at deny
    exact pad (ap deny hit) (by decide)
  have sm := canHitSize sg (k:=0) (by decide) z y w
  apply stop.impI.classical.enlarge _ (by decide)
  simp only [price,K,N,depth]
  omega

/-- The new variable has displacement zero, regardless of the length of
the two previous assignments or of their respective encodings. -/
theorem BindingLaw.atZero (law : BindingLaw Γ good) (sg : depth good ≤ 1000)
    (B : Tag.Book Γ G S) (paid : Order.closed n adjoinF ∈ Γ)
    (nz : Pf Γ (number z) 0) (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (nw : Pf Γ (number w) 0) (na : AddSeed.Pf Γ (number a) 0)
    (ny : AddSeed.Pf Γ (number y) 0) (stack : AddSeed.Pf Γ (pairF w a y) 0)
    (head : Pf Γ (.mem w (S 2)) 0) (push : Pf Γ (ordered w ν σ) 0)
    (live : Pf Γ (.mem σ (S 2)) 0) :
    Pf Γ (assignedAt good (S 4) σ z y z) (2^232+220) := by
  have hit := law.answer B.basis paid sg nz.arithmetic zero nw.arithmetic na ny stack
  have value := headValue B paid nz zero head push live
  have tag := zeroTagged B.basis nz zero
  rw [numeralF] at zero
  have add := DecoderArithmetic.Unpair.sumZero B.basis.facts.data.basis.env
    nz.arithmetic (AddSeed.pad zero (by decide))
  exact assignedAtIntro (d:=2^232) sg
    (pad nw (by decide)) (pad nz (by decide)) (add.enlarge (by decide) (by decide))
    (pad tag (by decide)) (pad value (by decide)) (pad tag (by decide)) hit

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
