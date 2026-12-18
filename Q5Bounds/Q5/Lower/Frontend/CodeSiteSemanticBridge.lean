import Q5Bounds.Q5.Lower.Frontend.CodeSiteSemanticScan
import Q5Bounds.Q5.Lower.Frontend.CodeSiteSemanticCan

/-! # Reducing a comparison to a single internal evaluation row

The variable values, the number of the output, the stack code, and
the address are introduced by ordinary arithmetic rules. Their values
do not depend on the concrete product chosen to encode the answer.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

namespace Root
open Row.Rejection.Probe
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open Row.MP (sat satMap)
open HistoryAgreement (background)

variable {G : HF.Formula 1} {σ : Fin 6 → Fin n}
  {ν z p u o τ S H W : Fin n}

open Row.Rejection.Probe.Logic.Special
open DecoderArithmetic.Values (num)
open private Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {good : HF.Formula 1}

structure Point (Γ : List (HF.Formula n)) (x z o w y i : Fin n) : Prop where
  ny : AddSeed.Pf Γ (number y) 0
  stack : AddSeed.Pf Γ (pairF w z y) 0
  ni : AddSeed.Pf Γ (number i) 0
  entry : ∃ r b, Address Γ 1 i x y o o r b

theorem Point.map (pt : Point Γ x z o w y i) (e : Force.extend g Γ Δ) :
    Point Δ (g x) (g z) (g o) (g w) (g y) (g i) := by
  obtain ⟨r,b,t⟩ := pt.entry
  have p := DecoderArithmetic.Values.carry e pt.stack
  rw [Line.rename_pair] at p
  exact ⟨num e pt.ny,p,num e pt.ni,g r,g b,t.map e⟩

theorem withPoint (A : Base Γ)
    (nx : AddSeed.Pf Γ (number x) 0) (nz : AddSeed.Pf Γ (number z) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (no : AddSeed.Pf Γ (number o) 0)
    (one : AddSeed.Pf Γ (numeralF o 1) 0)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ y i, Point Δ (g x) (g z) (g o) (g w) y i → Pf Δ .bot d) :
    Pf Γ .bot (d+13200) := by
  refine Counter.join (d:=d+9900) A (AddSeed.pad nw (by decide)) (AddSeed.pad nz (by decide)) ?_
  intro Θ e ny sy
  refine Counter.join (d:=d+6600) (A.map e) (AddSeed.pad ny (by decide))
    (AddSeed.pad (num e no) (by decide)) ?_
  intro Θ₁ j nb pb
  have x₁ := Force.comp e j
  refine Counter.join (d:=d+3300) (A.map x₁) (AddSeed.pad (num x₁ nx) (by decide))
    (AddSeed.pad nb (by decide)) ?_
  intro Θ₂ k nr pr
  have x₂ := Force.comp x₁ k
  refine Counter.join (d:=d) (A.map x₂) (AddSeed.pad (num x₂ no) (by decide))
    (AddSeed.pad nr (by decide)) ?_
  intro Θ₃ t ni pi
  have x₃ := Force.comp x₂ t
  have k' := Force.comp k t
  have j' := Force.comp j k'
  have inner := DecoderArithmetic.Values.carry k' pb
  have middle := DecoderArithmetic.Values.carry t pr
  have stack := DecoderArithmetic.Values.carry j' sy
  rw [Line.rename_pair] at inner middle stack
  exact use x₃ 3 0 ⟨num j' ny,stack,ni,1,2,
    (Index.liftNum x₃ one).enlarge (by decide) (by decide),
    pi.enlarge (by decide) (by decide),middle.enlarge (by decide) (by decide),
    inner.enlarge (by decide) (by decide)⟩

/-- A checker deals with a bounded address set and its row laws.
    The conclusion has no dependency on its arithmetic compression. -/
def Checks (Γ : List (HF.Formula n)) (good : HF.Formula 1) (X x r w : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ W l, Bounded Δ good W l →
      Evaluates Δ member (fun _ => W) (g X) (g x) (g r) (g w) l

/-- What remains of the internal semantic induction after both scans.
    This contract uses only literal membership of syntax and emission
    addresses, and concludes an existential in the object language. -/
def Decode (Γ : List (HF.Formula n)) (good : HF.Formula 1) (H S x z b w : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → Observed Δ (g H) (g S) (g x) (g z) (g b) →
    ∀ o y i, AddSeed.Pf Δ (number o) 0 → AddSeed.Pf Δ (numeralF o 1) 0 →
    Point Δ (g x) (g z) o (g w) y i → Pf Δ (can good i) (2^244)

theorem Scans.provide (a₀ : Scans Γ H S (σ 1) x (σ 5) b u w)
    (C : Input Γ G σ x z p u a ν) (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (tree : Logic.Read Γ b b b b (shell .x) a)
    (nr : Pf Γ (number (σ 5)) 0) (nb : Pf Γ (number b) 0)
    (nw : Pf Γ (number w) 0)
    (small : depth good ≤ 1000)
    (decode : Decode Γ good H S x z b w)
    (checks : Checks Γ good (σ 1) x (σ 5) w)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ F η l, Registered Δ F →
        Result Δ F η (g x) (g w) l → Evaluates Δ F η (g (σ 1)) (g x) (g (σ 5)) (g w) l →
        Pf Δ .bot (2^244+2^237)) :
    Pf Γ .bot (2^244+2^237+2^236+15000) := by
  refine pad (a₀.inspect (d:=2^244+2^237+14200) C zero tree nr nb nw ?_) (by decide)
  intro m Δ f e seen
  obtain ⟨o,no,one,_⟩ := seen.grammar
  refine withPoint (d:=2^244+2^237+1000) (C.book.basis.map e) (C.map e).nx.arithmetic
    (C.map e).nz.arithmetic (Row.MP.numMap e nw).arithmetic no one ?_
  intro k Θ g j y i pt
  have t := Force.comp e j
  have verified := decode t (seen.map j) (g o) y i (num j no) (Index.liftNum j one) pt
  refine pad (withCan (d:=2^244+2^237) small pt.ni verified ?_) (by decide)
  intro k' Ξ q t' W l bounded hit low
  have h := Force.comp t t'
  have h' := Force.comp j t'
  have ready := pt.map t'
  obtain ⟨r,s,addr⟩ := ready.entry
  have nZero := Deriv.arithmetic (e:=0) (C.map h).nz
  have eZero := Index.liftNum h zero
  have nOne := num h' no
  have eOne := Index.liftNum h' one
  refine use h member (fun _ => W) l (a₀.paid.map h) ?_ (checks h W l bounded)
  exact ⟨bounded.nl,(q ∘ g ∘ f) z,q (g o),q y,q i,q (g o),r,s,
    AddSeed.pad nZero (by decide),AddSeed.pad eZero (by decide),
    AddSeed.pad nOne (by decide),AddSeed.pad eOne (by decide),
    AddSeed.pad ready.ny (by decide),AddSeed.pad ready.stack (by decide),
    addr,ready.ni,low,pad hit (by decide)⟩

/-- Choose the two sets and prove their finite closure tests. Only
    those choices have to be shared across the two inspections. -/
def Prepare (Ω : List (HF.Formula 1)) (G good : HF.Formula 1) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {ρ : Fin 7 → Fin n} {x z p u a ν : Fin n},
    Force.extend ρ (history (background Ω) G) Γ →
    Input Γ G (ρ ∘ Prepared.slots) x z p u a ν →
    Pf Γ (number (ρ 6)) 0 → Pf Γ (number (ρ 3)) 0 →
    ∀ b, Pf Γ (number b) 0 → AddSeed.Pf Γ (numeralF z 0) 0 →
    Logic.Read Γ b b b b (shell .x) a →
    ∀ w τ, Pf Γ (.mem w (ρ 0)) 0 → Pf Γ (ordered w ν τ) 0 →
    Pf Γ (.mem τ (ρ 0)) 0 → Pf Γ (number w) 0 → Pf Γ (sat (ρ 0) (ρ 1) b τ) 0 →
    (∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ H S, Scans Δ H S (g (ρ 6)) (g x) (g (ρ 3)) (g b) (g u) (g w) →
        Decode Δ good H S (g x) (g z) (g b) (g w) →
        Pf Δ .bot (2^244+2^238)) → Pf Γ .bot (2^244+2^239)

def Tests (Ω : List (HF.Formula 1)) (G good : HF.Formula 1) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {ρ : Fin 7 → Fin n} {x z p u a ν : Fin n},
    Force.extend ρ (history (background Ω) G) Γ →
    Input Γ G (ρ ∘ Prepared.slots) x z p u a ν →
    Pf Γ (number (ρ 6)) 0 → Pf Γ (number (ρ 3)) 0 →
    ∀ w, Pf Γ (number w) 0 → Checks Γ good (ρ 6) x (ρ 3) w

theorem semanticOfScans {Ω : List (HF.Formula 1)}
    (small : depth good ≤ 1000) (prepare : Prepare Ω G good) (tests : Tests Ω G good) :
    Semantic Ω G := by
  intro n Γ ρ x z p u a ν i core nX nr b nb zero tree w τ live head st nw pos use
  have valid : Checks Γ good (ρ 6) x (ρ 3) w := tests i core nX nr w nw
  refine prepare i core nX nr b nb zero tree w τ live head st nw pos ?_
  intro m Δ f e H S scan decode
  have r := Row.MP.numMap e nr
  have e₀ := core.map e
  have tr := tree.map e
  have z₀ := Index.liftNum e zero
  have b₀ := Row.MP.numMap e nb
  have w₀ := Row.MP.numMap e nw
  refine pad (Scans.provide (σ:=f ∘ ρ ∘ Prepared.slots) scan e₀ z₀ tr r b₀ w₀ small decode ?_ ?_) (by decide)
  · change Checks Δ good (f (ρ 6)) (f x) (f (ρ 3)) (f w)
    intro k Θ g j W l bound
    exact valid (Force.comp e j) W l bound
  · intro k Θ g j F η l reg ans test
    exact use (Force.comp e j) F η l reg ans test

/-- The two remaining deductions share the same first-order definition
    of a good table. The definition is fixed before the request arrives. -/
def Verification (Ω : List (HF.Formula 1)) (G : HF.Formula 1) : Prop :=
  ∃ good : HF.Formula 1, depth good ≤ 1000 ∧ Prepare Ω G good ∧ Tests Ω G good

theorem Verification.semantic {Ω : List (HF.Formula 1)}
    (h : Verification Ω G) : Semantic Ω G := by
  obtain ⟨_,sm,prepare,tests⟩ := h
  exact semanticOfScans sm prepare tests
end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
