import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonEmission
import Q5Bounds.Q5.Lower.Frontend.CodeTableInductionAnswer

/-! # Reading both semantic predicates at the actual numerical request

The two scans use different radii and products. Their outputs refer to
the original sets. Cutting those facts into the context allows the
decoder to use them with the received set-theoretic truth assertion.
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

/-- A single separation template suffices to compress any given set
    of addresses. The last three environment slots are unused. -/
def member : HF.Formula 5 := .mem 0 1

theorem testMember (i H : Fin n) :
    Strong.test member (fun _ => H) i = .mem i H := rfl

def Hit (Γ : List (HF.Formula n)) (H x y z : Fin n) : Prop :=
  ∃ i h r b, Address Γ 1 i x y z h r b ∧ Pf Γ (.mem i H) 0

theorem Hit.map (a : Hit Γ H x y z) (e : Force.extend g Γ Δ) :
    Hit Δ (g H) (g x) (g y) (g z) := by
  obtain ⟨i,h,r,b,addr,p⟩ := a
  exact ⟨g i,g h,g r,g b,addr.map e,carry e p⟩

structure Observed (Γ : List (HF.Formula n)) (H S x z b : Fin n) : Prop where
  emitted : Hit Γ H z x b
  grammar : ∃ o, AddSeed.Pf Γ (number o) 0 ∧ AddSeed.Pf Γ (numeralF o 1) 0 ∧
    Hit Γ S o z x

theorem Observed.map (a : Observed Γ H S x z b) (e : Force.extend g Γ Δ) :
    Observed Δ (g H) (g S) (g x) (g z) (g b) := by
  obtain ⟨o,no,one,valid⟩ := a.grammar
  exact ⟨a.emitted.map e,g o,DecoderArithmetic.Values.num e no,Index.liftNum e one,valid.map e⟩

structure Scans (Γ : List (HF.Formula n)) (H S X x r b u w : Fin n) : Prop where
  paid : Registered Γ member
  emission : Index.Emission Γ member (fun _ => H) X x b u w
  grammar : Index.Grammar Γ member (fun _ => S) X x r w

theorem Scans.map (a : Scans Γ H S X x r b u w) (e : Force.extend g Γ Δ) :
    Scans Δ (g H) (g S) (g X) (g x) (g r) (g b) (g u) (g w) := by
  refine ⟨a.paid.map e,?_,?_⟩
  · intro k Θ f i
    exact a.emission (Force.comp e i)
  · intro k Θ f i
    exact a.grammar (Force.comp e i)

private theorem attach {i H : Fin n} (hit : Pf Γ (.mem i H) (2^242))
    (body : Pf (.mem i H :: Γ) .bot d) : Pf Γ .bot (max d (2^242) + 3) := by
  have t : price ((HF.Formula.mem i H).imp .bot) ≤ Strong.K := by
    simp [price,depth,Strong.K]
  exact (hit.cut body).enlarge (max_le (max_le le_rfl t) le_rfl) (by omega)

/-- The two closure tests guarantee both concrete addresses with the
    actual x and b, at hypothesis height zero, in one extension. -/
theorem Scans.inspect (a₀ : Scans Γ H S (σ 1) x (σ 5) b u w)
    (C : Input Γ G σ x z p u a ν)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (tree : Logic.Read Γ b b b b (shell .x) a)
    (nr : Pf Γ (number (σ 5)) 0) (nb : Pf Γ (number b) 0)
    (nw : Pf Γ (number w) 0)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → Observed Δ (g H) (g S) (g x) (g z) (g b) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^242) + 2^236 + 6) := by
  refine pad (Index.matchRowOf (d:=max d (2^242)+2^235+6) C zero tree nb nw
    a₀.paid a₀.emission ?_) (by omega)
  intro m Δ f e i h r y addr he
  refine pad (attach (i:=i) (H:=f H) (d:=max d (2^242)+2^235+3) he ?_) (by omega)
  have ext := Force.addContext Δ (HF.Formula.mem i (f H))
  have k := Force.comp e ext
  have seen : Hit (.mem i (f H) :: Δ) (f H) (f z) (f x) (f b) :=
    ⟨i,h,r,y,addr.map ext,get List.mem_cons_self⟩
  have captured := a₀.map k
  refine pad (Index.grammarRow (d:=max d (2^242)+3) (C.map k) (Index.liftNum k zero)
    (Row.MP.numMap (a:=σ 5) k nr) (Row.MP.numMap k nw) captured.paid captured.grammar ?_) (by omega)
  intro m₁ Θ g j o l t s y no one pos hs
  refine attach (i:=l) (H:=g (f S)) (d:=d) hs ?_
  have add := Force.addContext Θ (HF.Formula.mem l (g (f S)))
  have h' := Force.comp j add
  exact body (Force.comp k h') ⟨seen.map h',o,DecoderArithmetic.Values.num add no,
    Index.liftNum add one,l,t,s,y,pos.map add,get List.mem_cons_self⟩
end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
