import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericSingleton

/-! # The head answer from its local one-row law

Three applications of the arithmetic pairing graph determine the address
of the term. Only the verification of the row implications depends on
the particular test defining a good table.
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

theorem withNumericAddress (A : Base Γ)
    (nh : AddSeed.Pf Γ (number h) 0) (label : AddSeed.Pf Γ (numeralF h k) 0)
    (np : AddSeed.Pf Γ (number p) 0) (na : AddSeed.Pf Γ (number a) 0)
    (nb : AddSeed.Pf Γ (number b) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ i r w, AddSeed.Pf Δ (number i) 0 →
        Address Δ k i (g p) (g a) (g b) (g h) r w → Pf Δ .bot d) :
    Pf Γ .bot (d+9900) := by
  refine join (d:=d+6600) A (AddSeed.pad na (by decide)) (AddSeed.pad nb (by decide)) ?_
  intro Δ e nw inner
  refine join (d:=d+3300) (A.map e) (AddSeed.pad (num e np) (by decide))
    (AddSeed.pad nw (by decide)) ?_
  intro Θ u nr middle
  have s := Force.comp e u
  refine join (d:=d) (A.map s) (AddSeed.pad (num s nh) (by decide))
    (AddSeed.pad nr (by decide)) ?_
  intro Ξ t ni outer
  have v := Force.comp s t
  have inside := DecoderArithmetic.Values.carry (Force.comp u t) inner
  have mid := DecoderArithmetic.Values.carry t middle
  rw [Line.rename_pair] at inside mid
  exact go v 0 1 2 ni ⟨(Index.liftNum v label).enlarge (by decide) (by decide),
    outer.enlarge (by decide) (by decide),mid.enlarge (by decide) (by decide),
    inside.enlarge (by decide) (by decide)⟩

def HeadLaw (Γ : List (HF.Formula n)) (good : HF.Formula 1) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ z w y i r t W,
      AddSeed.Pf Δ (number z) 0 → AddSeed.Pf Δ (numeralF z 0) 0 →
      AddSeed.Pf Δ (number w) 0 → AddSeed.Pf Δ (number y) 0 →
      AddSeed.Pf Δ (pairF w z y) 0 → AddSeed.Pf Δ (number i) 0 →
      Address Δ 0 i z y w z r t → SingleRow Δ W i → Pf Δ (accepts good W) (2^240)

theorem headAnswerOfSingle (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (sg : depth good ≤ 1000) (law : HeadLaw Γ good) :
    HeadAnswer Γ good := by
  intro m Δ g e z w y nz zero nw ny stack
  let N := (CanHit good 0 z y w).imp .bot
  let i := Force.addContext Δ N
  have stop : Pf (N::Δ) .bot (2^240+12000) := by
    have l := Force.comp e i
    refine pad (withNumericAddress (d:=2^240+1100) (A.map l) (num i nz) (Index.liftNum i zero)
      (num i nz) (num i ny) (num i nw) ?_) (by decide)
    intro k Θ f j idx r t ni addr
    have v := Force.comp l j
    refine pad (Row.Unary.Lookup.openAdjoin (P:=.bot) (d:=2^240+1000)
      (closedMap v paid) (f z) idx (of_decide_eq_true rfl) ?_) (by decide)
    intro k' Ξ q u W ins
    have post := Force.comp j u
    have full := Force.comp i post
    have all := Force.comp e full
    have zz := Index.liftNum full zero
    have ss := DecoderArithmetic.Values.carry full stack
    rw [Line.rename_pair] at ss
    have zero' := zz
    rw [numeralF] at zero'
    have row : SingleRow Ξ W (q idx) :=
      ⟨q (f z),zero'.enlarge (show AddSeed.K ≤ K by decide) le_rfl,ins⟩
    have ok := law all _ _ _ _ _ _ W (num full nz) zz (num full nw)
      (num full ny) ss (num u ni) (addr.map u) row
    have answer := row.answer (A.map all) sg (num u ni) ok
    have hit := hitAtAddress sg (by decide) (addr.map u) answer
    have deny := carry post (get (Γ:=N::Δ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N at deny
    rw [rename,canHitMap] at deny
    exact pad (ap deny hit) (by decide)
  have sm := canHitSize sg (k:=0) (by decide) z y w
  apply stop.impI.classical.enlarge _ (by decide)
  simp only [price,K,N,depth]
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
